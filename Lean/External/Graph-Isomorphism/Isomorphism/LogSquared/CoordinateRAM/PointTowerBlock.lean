module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerPivot

@[expose] public section

/-! # An active extension coordinate contributes every prime-field pivot in its block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
namespace TowerReduction

variable {F V : Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]

variable {K : Type} [Field K] [DecidableEq K] [Algebra F K] [Module K V]
    [IsScalarTower F K V] {k n : ℕ} (b : Basis (Fin k) F K)

abbrev block (c : V →ₗ[K] K) :=
  (List.finRange k).map fun j => (b.coord j).comp (c.restrictScalars F)

omit [DecidableEq F] [DecidableEq K] [Module F V] [IsScalarTower F K V] in
theorem separate (j : Fin k) (c : V →ₗ[K] K) (w : V) (hc : c w ≠ 0) :
    c ((b j / c w) • w) = b j := by
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hc]

omit [DecidableEq K] in
theorem block_zero (xs : List V) (pre post : List (V →ₗ[K] K)) (c : V →ₗ[K] K)
    (w z : V) (hw : w ∈ rowSpan K xs) (hp : ∀ d ∈ pre, d w = 0) (hc : c w ≠ 0) :
    c (reduceRows (expand b xs) ((pre ++ c :: post).flatMap (block b)) z) = 0 := by
  apply b.ext_elem
  intro j
  let f := fun i => (b.coord i).comp (c.restrictScalars F)
  obtain ⟨l,r,eq⟩ := List.append_of_mem (List.mem_finRange j)
  have hj : j ∉ l := by
    have nd := List.nodup_finRange k
    rw [eq,List.nodup_append] at nd
    exact fun h => nd.2.2 j h j (by simp) rfl
  let v := (b j / c w) • w
  have m : v ∈ rowSpan F (expand b xs) := by
    rw [expand_span]
    exact (rowSpan K xs).smul_mem _ hw
  rw [map_zero,Finsupp.zero_apply]
  change f j _ = 0
  have split : (pre ++ c :: post).flatMap (block b) =
      (pre.flatMap (block b) ++ l.map f) ++ f j :: (r.map f ++ post.flatMap (block b)) := by
    rw [List.flatMap_append,List.flatMap_cons,show block b c = (List.finRange k).map f from rfl,
      eq,List.map_append,List.map_cons]
    simp only [List.append_assoc,List.cons_append]
  rw [split]
  refine active _ _ _ _ v z m ?_ ?_
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨a,ha,t⟩ := List.mem_flatMap.mp h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
      simp [v,hp a ha]
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      change b.repr (c v) i = 0
      rw [separate b j c w hc,Basis.repr_self,Finsupp.single_apply,ite_eq_right (by
        intro e
        exact hj (e.symm ▸ hi))]
  · change b.repr (c v) j ≠ 0
    rw [separate b j c w hc,Basis.repr_self,Finsupp.single_eq_same]
    exact one_ne_zero

end TowerReduction
end GI.LogSquared.Wide.Wire.CoordinatePlay
end
