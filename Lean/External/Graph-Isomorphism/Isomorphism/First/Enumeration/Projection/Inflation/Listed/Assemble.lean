module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Assemble
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Returning to the walk
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked.Request

open GI.Faithful Formula ShortRead

open GI.Enumeration.Inflation (capacity enough)

theorem enumerationCompile (k i : ℕ) (w : Word ports output) : Nonempty (EnumerationListedProgram k i) := by
  obtain ⟨p,A,b,run⟩ := intrinsic k w
  refine ⟨⟨p,A,13*b,?_⟩⟩
  intro d hd N t h _ B U _ hu hw z hz s _ hc
  let x : Request := ⟨d,N,t,h.1.1.1.1,B,U,hu.le,hw,z⟩
  let C := capacity d i N
  have hl : x.input.length ≤ C^12 := payload_bound_enumeration hd h B U z hz
  have hC : 16 ≤ C := enough i (t.min_measure.trans h.1.1.1.1)
  have h₁ : 1 ≤ C^12 := Nat.one_le_pow _ _ (by omega)
  refine (run x s hc).mono ?_
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (GI.Tables.Size.add ((by decide : 2 ≤ 16).trans hC) hl h₁) _)

end GI.RAM.QuarticProjection.Inflation.Marked.Request
