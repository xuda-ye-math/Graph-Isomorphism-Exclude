module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Implementer
public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate

@[expose] public section

/-!
# Elimination for an ambient lift

For each spanning operator, test every coordinate of the intertwining
equation. Row elimination finds the full solution space. Extracting a
basis from that space and taking its first row specifies the lift.
The estimate counts row operations after the input tests are formed.
-/

namespace GI.Vector.Coordinates.ChiefSection.Action

open Module GI.FiniteAlgebra GI.ChiefStep

variable {F G U : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    (ρ : LinearRight F G U) (g : G) (b : List (End F U)) (c : Coordinates F (End F U))

def difference (v : End F U) : End F U →ₗ[F] End F U :=
  LinearMap.mulRight F v - LinearMap.mulLeft F (ρ.onEnd.act g v)

def liftTests : List (End F U → F) :=
  (b ×ˢ c.tests).map fun t x => t.2 (difference ρ g t.1 x)

variable [DecidableEq F]

theorem feasible (T : End F U) :
    T ∈ rowSpan F (kernelRows b (liftTests ρ g b c)) ↔ Intertwines ρ g b T := by
  have lin : ∀ d ∈ liftTests ρ g b c, LinearOnSpace (rowSpan F b) d := by
    intro d hd
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd
    exact linearOnSpace_of_linearMap (x.2.comp (difference ρ g x.1)) _
  rw [kernelRows_correct lin le_rfl]
  refine and_congr_right fun _ => ⟨fun h v hv => ?_,fun h d hd => ?_⟩
  · apply sub_eq_zero.mp
    apply c.separates
    intro t ht
    exact h _ (List.mem_map.mpr ⟨(v,t),List.mem_product.mpr ⟨hv,ht⟩,rfl⟩)
  · obtain ⟨⟨v,t⟩,hm,rfl⟩ := List.mem_map.mp hd
    change t (T * v - ρ.onEnd.act g v * T) = 0
    rw [h _ (List.mem_product.mp hm).1,sub_self,map_zero]

def solveLift : RowProgram.Plan F (End F U) (List (End F U)) :=
  (RowProgram.kernel b (liftTests ρ g b c)).bind fun k => RowProgram.extract k c.tests

def selected := ((solveLift ρ g b c).run RowProgram.service).headD 0

theorem cost :
    RowProgram.units (solveLift ρ g b c) ≤
      (5*b.length+3)*(b.length*c.tests.length) + (7*b.length+3)*c.tests.length := by
  rw [solveLift,RowProgram.units_bind]
  apply Nat.add_le_add
  · simpa only [liftTests,List.length_map,List.length_product] using
      RowProgram.kernel_units b (liftTests ρ g b c)
  · rw [RowProgram.kernel_run]
    simpa only [kernelRows_length] using
      RowProgram.extract_units (kernelRows b (liftTests ρ g b c)) c.tests

theorem selected_spec (ex : ∃ T, T ≠ 0 ∧ Intertwines ρ g b T) :
    selected ρ g b c ≠ 0 ∧ Intertwines ρ g b (selected ρ g b c) := by
  let x := kernelRows b (liftTests ρ g b c)
  obtain ⟨span,lin⟩ := echelon_correct x c.tests (fun z _ => c.separates z)
  unfold selected solveLift
  rw [Query.run_bind,RowProgram.kernel_run,RowProgram.extract_run]
  change (echelon x c.tests).headD 0 ≠ 0 ∧ Intertwines ρ g b ((echelon x c.tests).headD 0)
  rw [← feasible ρ g b c]
  change _ ∧ _ ∈ rowSpan F x
  rw [← span]
  obtain ⟨v,hv,h⟩ := ex
  have hx : v ∈ rowSpan F (echelon x c.tests) := by
    rw [span]
    exact (feasible ρ g b c v).mpr h
  generalize echelon x c.tests = ys at lin hx ⊢
  cases ys with
  | nil => exact (hv (by simpa [rowSpan] using hx)).elim
  | cons z zs =>
    have hn := lin.ne_zero (⟨0,by simp⟩ : Fin (z :: zs).length)
    exact ⟨hn,row_mem List.mem_cons_self⟩

end GI.Vector.Coordinates.ChiefSection.Action
