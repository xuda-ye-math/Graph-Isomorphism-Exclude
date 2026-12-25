module

public import GIReduce.Abelian.Preliminary.Split.Pair

@[expose] public section

/-!
# A common-top guard for the ordinary diagonal child

The matching projection includes the top. The guard exposes its
necessary consequence by testing generators and the representative.
It therefore also enforces the common-top condition when the service
returns a malformed answer.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport Subgroup

variable {H : Type} {Q : Type*} [Group H] [Group Q] [DecidableEq Q]
    (θ : H →* Q) (p : GeneratorCoset (H × H))

def live := (p.rep :: p.generators).all fun x => decide (θ x.1 = θ x.2)

theorem live_iff : live θ p = true ↔ p.solutions ⊆ (equalPairs θ θ : Set (H × H)) := by
  rw [live,List.all_eq_true]
  constructor
  · intro ok x hx
    have hr : p.rep ∈ equalPairs θ θ := (mem_equalPairs _ _ _).mpr (of_decide_eq_true (ok _ List.mem_cons_self))
    have hg : listGroup p.generators ≤ equalPairs θ θ :=
      (Subgroup.closure_le _).mpr fun y hy => (mem_equalPairs _ _ _).mpr
        (of_decide_eq_true (ok _ (List.mem_cons_of_mem _ hy)))
    change x ∈ equalPairs θ θ
    simpa only [inv_mul_cancel_right] using (equalPairs θ θ).mul_mem (hg (show x*p.rep⁻¹ ∈ listGroup p.generators from hx)) hr
  intro sub x hx
  apply decide_eq_true
  have hr : p.rep ∈ equalPairs θ θ := sub (mem_rightSet_self _ _)
  rcases List.mem_cons.mp hx with rfl | h
  · exact hr
  have hx : x * p.rep ∈ equalPairs θ θ := sub ((mul_mem_rightSet x _ _).mpr (subset_closure h))
  change x ∈ equalPairs θ θ
  simpa only [mul_inv_cancel_right] using (equalPairs θ θ).mul_mem hx ((equalPairs θ θ).inv_mem hr)

omit [DecidableEq Q] in
theorem doubled_le {L : List H} (hl : listGroup L ≤ θ.ker) :
    listGroup (productGenerators L L) ≤ equalPairs θ θ := by
  rw [listGroup_product]
  exact fun _ hx => (MonoidHom.mem_ker.mp (hl hx.1)).trans
    (MonoidHom.mem_ker.mp (hl hx.2)).symm

omit [DecidableEq Q] in
theorem saturated_le {L : List H} (hl : listGroup L ≤ θ.ker)
    (hp : p.solutions ⊆ (equalPairs θ θ : Set (H × H))) :
    (Cover.saturate (productGenerators L L) p).solutions ⊆ (equalPairs θ θ : Set (H × H)) := by
  have hr : p.rep ∈ equalPairs θ θ := hp (mem_rightSet_self _ _)
  have hg : listGroup p.generators ≤ equalPairs θ θ := by
    intro x hx
    have hx : x * p.rep ∈ equalPairs θ θ := hp ((mul_mem_rightSet x _ _).mpr hx)
    simpa only [mul_inv_cancel_right] using (equalPairs θ θ).mul_mem hx
      ((equalPairs θ θ).inv_mem hr)
  intro x hx
  have ht : x * p.rep⁻¹ ∈ listGroup p.generators ⊔ listGroup (productGenerators L L) := by
    rw [← listGroup_append]
    exact hx
  change x ∈ equalPairs θ θ
  simpa only [inv_mul_cancel_right] using (equalPairs θ θ).mul_mem
    ((sup_le hg (doubled_le θ hl)) ht) hr

theorem diagonal_live {L A : List H} (hl : listGroup L ≤ θ.ker)
    (ha : listGroup A = ⊤) (hp : live θ p = true) :
    (diagonal L A p).left.solutions ⊆ (equalPairs θ θ : Set (H × H)) ∧
    (diagonal L A p).right.solutions ⊆ (equalPairs θ θ : Set (H × H)) := by
  refine ⟨saturated_le θ (Paired.diagonalCoset A) hl ?_,
    saturated_le θ p hl ((live_iff θ p).mp hp)⟩
  rw [Paired.diagonalCoset_exact ha]
  exact fun _ hx => congrArg θ hx

end GI.Abelian.Preliminary.Split
