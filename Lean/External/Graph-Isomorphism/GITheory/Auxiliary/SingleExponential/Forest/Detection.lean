module

public import GITheory.Auxiliary.SingleExponential.Forest.TileRoots

@[expose] public section

/-!
# Detecting an outside quotient

The simple quotient located on an outside vertex has the same alternating
degree as the selected class. The vertex cannot lie in a domain already
known to be independent. Among the remaining top domains, a smaller
descendant cannot have this degree. At a top itself the identification
would force equality of the original kernels.
-/

namespace GI.Auxiliary.SingleExponential.Forest.Tree

open Equiv GI.Position.Batches.Mixed

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} {w : Finset X}

theorem count_children (hw : w ∈ T.active H) : (T.children w).card ≤ w.card := by
  calc
    _ ≤ ∑ c ∈ T.children w, c.card := by
      simpa using Finset.sum_le_sum (s := T.children w) (f := fun _ => 1)
        (g := Finset.card) (fun c hc => Finset.card_pos.mpr
          (T.inhabited c (T.child.mp hc).1))
    _ = _ := T.sum_children (T.active_large hw)

theorem atVertex_one (g : T.stab H w) (h : ∀ x ∈ w, g.val.val x = x) :
    T.atVertex H w g = 1 := by
  apply Subtype.ext
  ext i : 1
  apply Subtype.ext
  rw [T.atVertex_apply]
  apply move_eq_of_mem
  intro x hx
  rw [h x ((T.child.mp i.property).2.1.1 hx)]
  exact hx

namespace Crown

variable (R : T.Crown H) (u : T.tops H)

theorem project_eq {g k : H} (h : ∀ x ∈ u.val, g.val x = k.val x) :
    R.project u g = R.project u k := by
  apply inv_mul_eq_one.mp
  rw [← map_inv,← map_mul]
  apply MonoidHom.mem_ker.mp
  apply (R.in_ker u _).mpr
  intro v hv
  apply move_eq.mp
  apply move_eq_of_mem
  intro x hx
  change g.val.symm (k.val x) ∈ v
  rw [← h x ((T.child.mp hv).2.1.1 hx),symm_apply_apply]
  exact hx

include R in
theorem same_arity (hl : T.LargeAt H w)
    (e : T.image H w ≃* alternatingGroup (T.children u.val)) :
    (T.children w).card = (T.children u.val).card := by
  have hu := R.many u
  have hw : 1024 ≤ Nat.card (T.children w) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact hl.1
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
    Alternating.same_degree (by omega) (by omega) ((MulEquiv.subgroupCongr hl.2).symm.trans e)

theorem same_kernel (v : T.tops H) (e : T.image H v.val ≃* alternatingGroup (T.children u.val))
    (he : ∀ g : T.stab H v.val, e (T.atVertex H v.val g) = R.project u g.val) :
    (R.project u).ker = (R.project v).ker := by
  ext g
  have hg : e (T.atVertex H v.val (R.enter v g)) = R.project u g := he (R.enter v g)
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,← hg,map_eq_one_iff e e.injective]
  exact (map_eq_one_iff (MulEquiv.subgroupCongr (R.large v).2)
    (MulEquiv.subgroupCongr (R.large v).2).injective).symm

theorem not_independent (v : T.tops H) (hle : w ⊆ v.val)
    (hne : (R.project u).ker ≠ (R.project v).ker)
    (e : T.image H w ≃* alternatingGroup (T.children u.val))
    (he : ∀ g : T.stab H w, e (T.atVertex H w g) = R.project u g.val) :
    ¬Independent H (R.area v) := by
  intro h
  have := R.many u
  have := alternatingGroup.isSimpleGroup (by omega : 5 ≤ Nat.card (T.children u.val))
  obtain ⟨a,ha⟩ := exists_ne (1 : alternatingGroup (T.children u.val))
  obtain ⟨g,rfl⟩ := R.project_onto u a
  let k : H := ⟨_,h.compl.restrict _ g.property⟩
  have hk : R.project u g = R.project u k := by
    apply R.project_eq u
    intro x hx
    exact (mask_in (h.compl.fixed _ g.property) (Finset.mem_compl.mpr
      (Finset.disjoint_left.mp (R.disjoint_area u v hne) (R.self_le u hx)))).symm
  have ht : ∀ x ∈ w, k.val x = x := fun x hx =>
    mask_out (h.compl.fixed _ g.property) (fun hc =>
      Finset.mem_compl.mp hc (R.self_le v (hle hx)))
  let z : T.stab H w := ⟨k,(T.stab_iff R.valid).mpr (move_eq.mp
    (move_eq_of_mem fun x hx => by rw [ht x hx]; exact hx))⟩
  exact ha (hk.trans ((he z).symm.trans ((congrArg e (atVertex_one z ht)).trans (map_one e))))

include R in
theorem top_of_size (v : T.tops H) (ht : R.Thin v)
    (hw : w ∈ T.active H) (hle : w ⊆ v.val)
    (hs : (T.children v.val).card ≤ (T.children w).card) : w = v.val := by
  by_contra hn
  obtain ⟨c,hc,hl⟩ := T.below (T.active_node hw) (lt_of_le_of_ne hle hn)
  have hh := hs.trans ((count_children hw).trans (Finset.card_le_card hl))
  rw [R.child_size v hc] at hh
  have ht' := sep_square _ _ ht ((by decide : 4 ≤ 1024).trans (R.large v).1)
  have := R.le_thickness v
  omega

end Crown
end GI.Auxiliary.SingleExponential.Forest.Tree
