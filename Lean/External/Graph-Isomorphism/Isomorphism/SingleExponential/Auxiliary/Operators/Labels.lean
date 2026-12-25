module

public import GIReduce.Auxiliary.SingleExponential.Operators.Labels
public import Isomorphism.SingleExponential.Auxiliary.Basis.Lists
public import GIMachine.Quartic.Solvable.Inspect.Nonunit
public import GIMachine.Quartic.Affine.Nonunit.Central

@[expose] public section

/-!
# Primitive central idempotents in the original basis

The centralizer of the displayed basis is the center. Its ordered
kernel basis gives both a multiplication table for splitting and the
linear map back to the original algebra.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.BasisRAM

open Formula First GI.RAM.Quartic GI.FiniteAlgebra Module GI.Auxiliary.Residue
open GI.Auxiliary.SingleExponential.Operators.LabelOrder

private theorem center_columns {p n : ℕ} [Fact p.Prime] {A : Type}
    [Ring A] [Algebra (ZMod p) A] (b : Basis (Fin n) (ZMod p) A) :
    (axes (Center.basis b)).gens.map (Subalgebra.center (ZMod p) A).val =
      centralRows b b := by
  have e (i : Fin (centralRows b b).length) :
      (Center.basis b i).val = (centralRows b b).get i :=
    centralBasis_apply b b i
  simp only [axes,Coordinates.fromBasis,List.map_map,Function.comp_def,Subalgebra.coe_val,
    e,List.map_get_finRange]

variable {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A : α → Type} [∀ i, Ring (A i)] [∀ i, Algebra (ZMod (p i)) (A i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (A i)}
    (h : Nonunit.Visible Γ b)
include h

theorem centerMap :
    Map Γ (fun i => Center.basis (b i)) b
      (fun i => (Subalgebra.center (ZMod (p i)) (A i)).val.toLinearMap) := by
  have hw := h.centralRows (fun i => b i) h.basis
  exact ⟨⟨h.prime,Elimination.count hw⟩,⟨h.prime,h.size⟩,hw.congr fun i =>
    congrArg (matrix (b i)) (center_columns (b i)).symm⟩

set_option maxHeartbeats 500000 in
theorem centralLabels [∀ i, Finite (A i)] [∀ i, IsSemisimpleRing (A i)] :
    Word Γ (fun i => matrix (b i) ((values (b i)).map Subtype.val)) := by
  let c := fun i => Center.basis (b i)
  let a := fun i => Subalgebra.center (ZMod (p i)) (A i)
  let _ : ∀ i, DecidableEq (a i) := fun i => (c i).equivFun.injective.decidableEq
  have _ : ∀ i, IsReduced (a i) := fun i => Center.reduced
  let l := fun i => Solvable.labels (axes (c i))
  have f := centerMap h
  have hc := restricted h (fun i => (a i).val) (fun _ => Subtype.val_injective) f
  have hl := hc.labels
  have hn : Num Γ (fun i => (l i).length) :=
    (Elimination.count hl).congr fun i => List.length_map _
  have hx := (f.source.liftFin _).image (fun _ => Subtype.val)
    (hl.liftFin fun i => (l i).length) Sigma.snd (Num.finIndex Γ _)
  have hy := (f.liftFin _).apply _ hx
  apply (list_map (b := b) (l := l) (f := fun _ x => x.val.val) hn hy).congr
  intro i
  exact congrArg (matrix (b i)) (List.map_map (l := l i) (f := Center.down)
    (g := Subtype.val)).symm

end GI.RAM.Auxiliary.SingleExponential.BasisRAM
