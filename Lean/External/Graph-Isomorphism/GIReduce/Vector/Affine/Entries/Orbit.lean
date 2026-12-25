module

public import GITheory.Table.BoundedSchreier
public import GITheory.Group.Services.FactorList
public import GIReduce.Algebra.Finite.Transport.Result

@[expose] public section

/-!
# Recovering transporters from a bounded search

Only the orbit of the source is explored. When the search cannot finish,
the size of the permutation image itself exceeds the supplied cap.
-/

namespace GI.Vector.Affine.Orbit

open Tables.Bounded Sift FiniteAlgebra.Transport

variable {G X : Type*} [Group G] [DecidableEq X] (ρ : RightAction G X) (x : X)
    (s : List G) (R : List G) (y : X)

def read : Option (GeneratorCoset G) :=
  (R.find? fun r => decide (ρ.act x r = y)).map fun r => ⟨schreierList ρ x s R,r⟩

theorem read_exact (hs : listGroup s = ⊤) (h : Transversal ρ x s R) :
    answers (read ρ x s R y) = {g | ρ.act x g = y} := by
  ext g
  unfold read
  cases he : R.find? (fun r => decide (ρ.act x r = y)) with
  | none =>
    change False ↔ _
    refine iff_of_false id fun hg => ?_
    obtain ⟨r,hr,hrg⟩ := h.complete g (by rw [hs]; exact Subgroup.mem_top _)
    exact List.find?_eq_none.mp he r hr (decide_eq_true (hrg.trans hg))
  | some r =>
    have hv := List.find?_some he
    have hr : ρ.act x r = y := of_decide_eq_true hv
    change g * r⁻¹ ∈ listGroup (schreierList ρ x s R) ↔ ρ.act x g = y
    rw [schreier_correct h,hs,top_inf_eq,ρ.mem_stabilizer,ρ.act_mul,
      ← ρ.act_eq_iff,hr,eq_comm]

theorem read_length {u : GeneratorCoset G} (hu : read ρ x s R y = some u) :
    u.generators.length = R.length * (2 * s.length) := by
  obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp hu
  exact schreierList_length _ _ _ _

theorem overflow [Finite G] {cap : ℕ} (h : representatives ρ x s cap = none) :
    cap < Nat.card ρ.toPerm.range := by
  have : Finite ρ.toPerm.range := Finite.of_surjective _ ρ.toPerm.rangeRestrict_surjective
  by_contra! he
  obtain ⟨T,hT⟩ := representatives_complete (ρ := ρ) (x := x) (s := s) (cap := cap)
    (fun m => by
      rw [← reached_card]
      refine (reached_bound ρ x s (fun g : ρ.toPerm.range => g.val⁻¹ x) ?_ m).trans he
      intro g _
      exact ⟨ρ.toPerm.rangeRestrict g,ρ.inv_toPerm_apply g x⟩)
  rw [h] at hT
  contradiction

end GI.Vector.Affine.Orbit
