module

public import GITheory.Auxiliary.SingleExponential.Central.Signed
public import GIMachine.Quartic.Affine.Nonunit.Basis
public import GIMachine.Quartic.Elimination.Size
public import Mathlib.Algebra.Module.ZMod

@[expose] public section

/-!
# Matrices for projective lifts over varying centers

Only the prime basis enters the encoding. Additivity over the center
already implies linearity over the prime field, so the same table can
be used on both sides even when their centers differ.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

open Module Elimination

structure Space where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  V : Type
  [add : AddCommGroup V]
  [space : Module F V]
  [primeSpace : Module (ZMod p) V]
  n : ℕ
  positive : 0 < n
  b : Basis (Fin n) (ZMod p) V

namespace Space

attribute [instance] prime field add space primeSpace

variable (s : Space)

abbrev operators := (RowEnd s.F s.V)ˣ
abbrev first : Fin s.n := ⟨0,s.positive⟩
abbrev axes := Coordinates.fromBasis s.b
abbrev columns := s.axes.tests
abbrev vector (v : s.V) := row s.columns v
abbrev matrix (f : s.V → s.V) :=
  rows s.columns ((List.finRange s.n).map fun i => f (s.b i))
abbrev op (u : s.operators) := s.matrix (asEquiv u)
abbrev opCap := capacity s.p s.n s.n

def linear (u : s.operators) : s.V ≃ₗ[ZMod s.p] s.V where
  toAddEquiv := (asEquiv u).toAddEquiv
  map_smul' := ZMod.map_smul (asEquiv u).toAddEquiv

theorem matrix_rows (f : s.V → s.V) :
    s.matrix f = rows s.columns (s.axes.gens.map f) := by
  simp only [matrix,axes,Coordinates.fromBasis,List.map_map,Function.comp_def]

theorem op_length (u : s.operators) : (s.op u).length ≤ s.opCap := by
  apply (rows_length _ _).trans
  simp only [columns,axes,Coordinates.fromBasis,List.length_map,List.length_finRange,opCap]
  exact le_rfl

end Space

structure Visible {α : Type} (Γ : Formula.Context α) (x : α → Space) : Prop where
  prime : Num Γ (fun i => (x i).p)
  width : Num Γ (fun i => (x i).n)

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Space}
    (h : Visible Γ x)
include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) : Visible Δ (fun i => x (e i)) :=
  ⟨h.prime.pull e r hr,h.width.pull e r hr⟩

theorem liftFin (m : α → ℕ) : Visible (Γ.bindFin m) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
