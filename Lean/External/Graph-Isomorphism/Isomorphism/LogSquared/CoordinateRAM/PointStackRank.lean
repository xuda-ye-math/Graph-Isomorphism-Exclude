module

public import Isomorphism.LogSquared.CoordinateRAM.PointTowerCanonical
public import Isomorphism.LogSquared.CoordinateRAM.PointSpanRender

@[expose] public section

/-! # Use two explicit ordered bases and test rank before calling the cyclic solver -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
namespace StackRead

variable {K S V : Type} [Field K] [Group S] [AddCommGroup V] [Module K V]
    {m n : ℕ} {U W : Submodule K V}

def values (q : IndexedBasis K U) : List V := (List.finRange q.1).map (fun i => (q.2 i).val)

theorem explicit_values [DecidableEq K] (a : Basis (Fin n) K V) (xs : List V)
    (e : rowSpan K xs = U) :
    values (explicitBasis a U xs e) = canonicalBasisRows xs a := by
  simp only [values,explicitBasis]
  refine Eq.trans ?_ (List.map_get_finRange (canonicalBasisRows xs a))
  exact congrArg (fun f => (List.finRange _).map f)
    (funext fun i => rowsBasis_apply _ _ _ i)

def align (b : IndexedBasis K U) (c : IndexedBasis K W) (he : b.1 = c.1) :
    Basis (Fin b.1) K W := c.2.reindex (finCongr he.symm)

variable (ρ : ProjectiveRight K S V) (a : Basis (Fin n) K V)
    (solver : Stack.Cyclic ρ n)

theorem mismatch (b : IndexedBasis K U) (c : IndexedBasis K W) (he : b.1 ≠ c.1) :
    (Stack.withBases ρ a solver U W b c).answer = none := by
  obtain ⟨i,b⟩ := b
  obtain ⟨j,c⟩ := c
  change i ≠ j at he
  simp [Stack.withBases,he]

theorem equal_rank (b : IndexedBasis K U) (c : IndexedBasis K W) (he : b.1 = c.1) :
    (Stack.withBases ρ a solver U W b c).answer =
      (solver b.1 (Stack.rank_le b.2 a) (Stack.frame b.2) (Stack.frame (align b c he))
        (Stack.frame_injective _) (Stack.frame_injective _)).answer := by
  obtain ⟨i,b⟩ := b
  obtain ⟨j,c⟩ := c
  change i = j at he
  subst j
  have h : align (⟨i,b⟩ : IndexedBasis K U) (⟨i,c⟩ : IndexedBasis K W) rfl = c := by
    change c.reindex (Equiv.refl (Fin i)) = c
    simp
  simp [Stack.withBases]
  exact congrArg (fun e : Basis (Fin i) K W =>
    (solver i (Stack.rank_le b a) (Stack.frame b) (Stack.frame e)
      (Stack.frame_injective b) (Stack.frame_injective e)).answer) h.symm

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
