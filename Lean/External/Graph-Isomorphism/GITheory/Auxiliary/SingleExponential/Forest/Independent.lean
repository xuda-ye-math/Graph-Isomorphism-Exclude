module

public import GITheory.Auxiliary.SingleExponential.Forest.FiberNormal

@[expose] public section

/-!
# Independent invariant domains

A domain is independent when every element can be restricted to that
domain, extending by the identity on its complement, within the original
group. This assertion rules out diagonal dependence between the two
sides of a cut.
-/

namespace GI.Auxiliary.SingleExponential.Forest

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [DecidableEq X] {H : Subgroup (Perm X)} {D E : Finset X}

structure Independent (H : Subgroup (Perm X)) (D : Finset X) : Prop where
  fixed : Tree.Fixed H D
  restrict : ∀ g, ∀ hg : g ∈ H, mask g D (fixed g hg) ∈ H

theorem Independent.of_realize (hf : Tree.Fixed H D)
    (h : ∀ g : H, ∃ k : H, (∀ x ∈ D, k.val x = g.val x) ∧
      (∀ x ∉ D, k.val x = x)) : Independent H D := by
  refine ⟨hf,?_⟩
  intro g hg
  obtain ⟨k,hi,ho⟩ := h ⟨g,hg⟩
  have he : k.val = mask g D (hf g hg) := by
    ext x
    by_cases hx : x ∈ D
    · rw [mask_in _ hx]
      exact hi x hx
    rw [mask_out _ hx,ho x hx]
  exact he ▸ k.property

theorem Independent.pointwise (h : ∀ g ∈ H, ∀ x ∈ D, g x = x) : Independent H D := by
  refine of_realize (fun g hg => move_eq.mp (move_eq_of_mem fun x hx => ?_)) ?_
  · rwa [h g hg x hx]
  exact fun g => ⟨1,fun x hx => (h _ g.property x hx).symm,fun _ _ => rfl⟩

theorem Independent.compl [Fintype X] (hd : Independent H D) : Independent H Dᶜ := by
  apply of_realize (fun g hg => (hd.fixed _ hg).compl)
  intro g
  refine ⟨⟨g.val * mask g.val⁻¹ D (hd.fixed _ (H.inv_mem g.property)),
    H.mul_mem g.property (hd.restrict _ (H.inv_mem g.property))⟩,?_,?_⟩
  · intro x hx
    change g.val (mask _ _ _ x) = _
    rw [mask_out _ (Finset.mem_compl.mp hx)]
  intro x hx
  change g.val (mask _ _ _ x) = _
  rw [mask_in _ (by simpa using hx),Perm.inv_def,apply_symm_apply]

theorem Independent.union (hd : Independent H D) (he : Independent H E)
    (hde : Disjoint D E) : Independent H (D ∪ E) := by
  have h : Tree.Fixed H (D ∪ E) := by
    intro g hg x
    rw [Finset.mem_union,Finset.mem_union,hd.fixed g hg x,he.fixed g hg x]
  apply of_realize h
  intro g
  let d := mask g.val D (hd.fixed _ g.property)
  let e := mask g.val E (he.fixed _ g.property)
  refine ⟨⟨d*e,H.mul_mem (hd.restrict _ g.property) (he.restrict _ g.property)⟩,?_,?_⟩
  · intro x hx
    change d (e x) = g.val x
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (congrArg d (mask_out _ (Finset.disjoint_left.mp hde hx))).trans (mask_in _ hx)
    rw [show e x = g.val x from mask_in _ hx]
    exact mask_out _ (Finset.disjoint_right.mp hde ((he.fixed _ g.property x).mpr hx))
  intro x hx
  change d (e x) = x
  exact (congrArg d (mask_out _ (fun a => hx (Finset.mem_union_right _ a)))).trans
    (mask_out _ (fun a => hx (Finset.mem_union_left _ a)))

omit [DecidableEq X] in
theorem fixed_restriction (hf : Tree.Fixed H D) (g : H) :
    restrictPerm H.subtype D (fun k => hf _ k.property) g = 1 ↔
      ∀ x ∈ D, g.val x = x :=
  ⟨fun he x hx => congrArg (fun f : Perm D => (f ⟨x,hx⟩).val) he,
    fun h => Perm.ext fun x => Subtype.ext (h _ x.property)⟩

namespace Fibers

variable {I : Type} [Fintype I] [DecidableEq I] (B : Fibers H I)

def domain := Finset.univ.biUnion B.block

theorem mem_domain {x : X} : x ∈ B.domain ↔ ∃ i, x ∈ B.block i := by
  simp [domain]

theorem fixed : Tree.Fixed H B.domain := by
  intro g hg
  apply move_eq.mp
  apply move_eq_of_mem
  intro x hx
  obtain ⟨i,hi⟩ := B.mem_domain.mp hx
  exact B.mem_domain.mpr ⟨_,(B.equivariant ⟨g,hg⟩ i).mpr hi⟩

variable [Fintype X]

def outside : H →* Perm (B.domainᶜ : Finset X) :=
  restrictPerm H.subtype _ (fun g => (B.fixed _ g.property).compl)

theorem outside_ker (g : H) :
    g ∈ B.outside.ker ↔ ∀ x ∉ B.domain, g.val x = x := by
  have hf : Tree.Fixed H B.domainᶜ := fun _ hg => (B.fixed _ hg).compl
  rw [MonoidHom.mem_ker]
  simpa only [outside,Finset.mem_compl] using fixed_restriction hf g

omit [Fintype X] in
theorem realize_domain {N : Subgroup H} [N.Normal] (he : B.next = ⊤) (hn : N.map B.p = ⊤)
    [∀ i, Group.IsPerfect (B.coord i).range] (g : H) :
    ∃ k ∈ N, ∀ x ∈ B.domain, k.val x = g.val x := by
  obtain ⟨k,hk,hg⟩ := (show B.p g ∈ N.map B.p from hn.symm ▸ Subgroup.mem_top _)
  let u : B.p.ker := ⟨g*k⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,hg,mul_inv_cancel]⟩
  obtain ⟨v,hv,ht⟩ := B.realize he hn (fun i => (B.coord i).rangeRestrict u) Finset.univ
  refine ⟨v.val*k,N.mul_mem hv hk,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := B.mem_domain.mp ((B.fixed _ k.property x).mpr hx)
  have hl := congrArg (fun f : (B.coord i).range => (f.val ⟨k.val x,hi⟩).val)
    (ht i (Finset.mem_univ _))
  change v.val.val (k.val x) = (g.val * k.val⁻¹) (k.val x) at hl
  rw [Perm.mul_apply,Perm.inv_def,symm_apply_apply] at hl
  exact hl

theorem independent (he : B.next = ⊤) (hn : B.outside.ker.map B.p = ⊤)
    [∀ i, Group.IsPerfect (B.coord i).range] : Independent H B.domain := by
  apply Independent.of_realize B.fixed
  intro g
  obtain ⟨k,hk,hi⟩ := B.realize_domain he hn g
  exact ⟨k,hi,(B.outside_ker _).mp hk⟩

end Fibers
end GI.Auxiliary.SingleExponential.Forest
