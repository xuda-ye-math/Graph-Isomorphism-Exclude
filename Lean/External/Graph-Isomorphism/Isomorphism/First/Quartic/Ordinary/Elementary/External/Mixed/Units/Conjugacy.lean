module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Radical

@[expose] public section

/-!
# Comparing projections in a displayed prime-field algebra

The semantic section, the equality test and every cut are those of
`Intertwiner.compareProjections`. Only multiplication and the basis
dimension need to be supplied by the caller.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM

open Formula Image GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Quartic.Aligned.Common

open GI.FiniteAlgebra.Radical

section

variable {p n : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (ZMod p) A]
    (b : Basis (Fin n) (ZMod p) A)

abbrev stage : Stage :=
  let _ := b.equivFun.injective.decidableEq
  { p := p, B := A, c := Coordinates.fromBasis b }

def reduction : Reduction (stage b) :=
  let d := Basis.singleton (Fin 1) (ZMod p)
  ⟨radicalBasis d b,(radicalBasis_correct d b).2.2⟩

theorem compare_eq (e f : A) :
    let _ := b.equivFun.injective.decidableEq
    Intertwiner.compareProjections (Basis.singleton (Fin 1) (ZMod p)) b e f =
      Cut.liftDecision (stage b).c (reduction b).xs (reduction b).span e f := by
  rfl

end

variable {α : Type} {Γ : Formula.Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)} (h : Nonunit.Visible Γ b)
include h

theorem stage_ready : Ready Γ (fun i => stage (b i)) :=
  ⟨h.prime,h.width,h.basis,h.product⟩

theorem compare (e f : ∀ i, A i)
    (he : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (b i)).tests (e i)))
    (hf : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (b i)).tests (f i))) :
    Word Γ (fun i => Elimination.result (Coordinates.fromBasis (b i)).tests
      (Intertwiner.compareProjections (Basis.singleton (Fin 1) (ZMod (p i))) (b i) (e i) (f i))) := by
  have a := (stage_ready h).liftDecision h.one (fun i => reduction (b i))
    (radical_basis h) e f he hf
  exact a.congr (fun i => by rw [compare_eq])


end GI.RAM.First.Quartic.Inflation.Affine.Mixed.UnitRAM
