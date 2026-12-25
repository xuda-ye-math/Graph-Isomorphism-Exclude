module

public import GITheory.Auxiliary.SingleExponential.Forest.Domains

@[expose] public section

/-!
# The actual direct product map

Each coordinate is the restriction to an original domain followed by
the supplied numbering of its letters. Single-coordinate lifts are
the original permutations masked off that domain. Multiplying these
lifts realizes arbitrary tuples of independent values.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Domains

open Equiv GI.Position.Batches.Mixed

variable {X I : Type} [DecidableEq X]
  {H : Subgroup (Perm X)} (D : Domains H I)

abbrev Numbering := ∀ i, D.block i ≃ Fin (D.block i).card

variable (e : D.Numbering)

def act (i : I) : H →* Perm (Fin (D.block i).card) :=
  (e i).permCongrHom.toMonoidHom.comp
    (restrictPerm H.subtype (D.block i) (fun g => (D.independent i).fixed _ g.property))

theorem act_apply (i : I) (g : H) (x : D.block i) :
    D.act e i g (e i x) =
      e i ⟨g.val x.val,((D.independent i).fixed _ g.property x.val).mpr x.property⟩ := by
  let p : Perm (D.block i) := g.val.subtypePerm ((D.independent i).fixed _ g.property)
  change ((e i).permCongr p) (e i x) = e i (p x)
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]

theorem act_eq (i : I) (g h : H) :
    D.act e i g = D.act e i h ↔ ∀ x ∈ D.block i, g.val x = h.val x := by
  constructor
  · intro he x hx
    have hm := DFunLike.congr_fun he (e i ⟨x,hx⟩)
    rw [D.act_apply,D.act_apply] at hm
    exact congrArg Subtype.val ((e i).injective hm)
  intro he
  apply Perm.ext
  intro x
  obtain ⟨y,rfl⟩ := (e i).surjective x
  rw [D.act_apply,D.act_apply]
  exact congrArg (e i) (Subtype.ext (he _ y.property))

def isolate (i : I) : H →* H :=
  (maskHom H.subtype (D.block i) (fun g => (D.independent i).fixed _ g.property)).codRestrict _
    (fun g => (D.independent i).restrict _ g.property)

theorem act_isolate (i : I) (g : H) : D.act e i (D.isolate i g) = D.act e i g :=
  (D.act_eq e _ _ _).mpr (fun _ hx => mask_in ((D.independent i).fixed _ g.property) hx)

theorem act_other {i j : I} (h : i ≠ j) (g : H) : D.act e j (D.isolate i g) = 1 := by
  rw [← map_one (D.act e j)]
  exact (D.act_eq e _ _ _).mpr (fun _ hx => mask_out
    ((D.independent i).fixed _ g.property) (Finset.disjoint_right.mp (D.separate i j h) hx))

def project : H →* ∀ i, (D.act e i).range := MonoidHom.pi fun i => (D.act e i).rangeRestrict

theorem injective : Function.Injective (D.project e) := by
  intro g h he
  apply Subtype.ext
  ext x
  obtain ⟨i,hi⟩ := D.cover x
  exact (D.act_eq e i g h).mp (congrArg Subtype.val (congrFun he i)) x hi

theorem realize (z : ∀ i, (D.act e i).range) (s : Finset I) :
    ∃ g : H, ∀ i ∈ s, D.act e i g = (z i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg⟩ := ih
    obtain ⟨k,hk⟩ := (D.act e i).range.mul_mem
      ((D.act e i).range.inv_mem (show D.act e i g ∈ (D.act e i).range from ⟨g,rfl⟩))
      (z i).property
    refine ⟨g * D.isolate i k,?_⟩
    intro j hj
    rw [map_mul]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [D.act_isolate,hk,mul_inv_cancel_left]
    rw [D.act_other e (i := i) (j := j) (fun h => hi (h.symm ▸ hj)),mul_one,hg j hj]

variable [Fintype I]

theorem surjective : Function.Surjective (D.project e) := by
  intro z
  obtain ⟨g,hg⟩ := D.realize e z Finset.univ
  exact ⟨g,funext fun i => Subtype.ext (hg i (Finset.mem_univ i))⟩

noncomputable def split : H ≃* ∀ i, (D.act e i).range :=
  MulEquiv.ofBijective _ ⟨D.injective e,D.surjective e⟩

omit [Fintype I] in
theorem series [Fintype X] (h : Series H) (i : I) : Series (D.act e i).range :=
  h.image _ (D.act e i).rangeRestrict_surjective

end GI.Auxiliary.SingleExponential.Forest.Domains
