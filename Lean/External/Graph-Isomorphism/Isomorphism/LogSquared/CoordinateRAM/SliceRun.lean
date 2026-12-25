module

public import Isomorphism.LogSquared.CoordinateRAM.SliceAdvance

@[expose] public section

/-! # Uniform rank-one projection in the input algebra representation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module GI.LogSquared.Coordinates.Native.Corners
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

variable {E V : α → Type} [∀ i, Field (E i)] [∀ i, Algebra (ZMod (p i)) (E i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (E i) (V i)]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, IsScalarTower (ZMod (p i)) (E i) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (End (E i) (V i))} (h : Nonunit.Visible Γ b)
    [∀ i, FiniteDimensional (E i) (V i)] [∀ i, Nontrivial (V i)]
    (dim : Num Γ (fun i => finrank (E i) (V i)))

include h dim
theorem projection :
    Word Γ (fun i => row (Coordinates.fromBasis (b i)).tests
      (Slice.primitive (Coordinates.fromBasis (b i))).proj) := by
  let d := fun i => Coordinates.fromBasis (b i)
  let s := fun i (k : ℕ) => (Slice.next (d i))^[k] (Slice.whole (E i) (V i))
  let v := fun i (k : ℕ) => row (d i).tests (s i k).proj
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin fun z => v z.1 z.2
  have inc : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
  have step : Word Δ (fun z => v z.1 (z.2+1)) := by
    apply (advance (h.weaken inc) (fun z => s z.1 z.2) (Word.input Δ none)).congr
    intro z
    simp only [v,s,d,Function.iterate_succ_apply']
  refine Word.iterate (v := v) h.one dim step
    ((h.width.add (Num.const _ 1)).add (h.width.mul h.prime)) ?_
  exact fun i k _ => Coeff.vector_length (d i).tests (fun c => c (s i k).proj)

end GI.LogSquared.Wide.Wire.CoordinatePlay.CornerPlay
end
