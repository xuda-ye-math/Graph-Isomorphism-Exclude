module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreGlobal

@[expose] public section

/-! # Restrict the fixed-letter tests to the current trial subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq
attribute [local instance] vectorEq heavyVectors formEq forms
variable {x : α → PointBoard}
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)
    (v : ∀ i, (globalHeavy (x i).D).Vectors → Bits)
    (f : ∀ i, (globalHeavy (x i).D).Forms → Bits)

def VectorAccess (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, (globalHeavy (x (e i)).D).Vectors, Word Δ (fun i => v (e i) (y i)) →
      Num Δ (fun i => @Fintype.card _ (heavyVectors (x (e i)).D
        (Main (x (e i)).D).subtype (main_names (x (e i)).D) (y i).1)) ∧
      ∀ g : ∀ i, Main (x (e i)).D, Scan.Table Δ (fun i => (x (e i)).fullAction (g i).val) →
        Num Δ (fun i => bit (g i ∈ (globalHeavy (x (e i)).D).atVector (y i)))

theorem vectorMatches (d : Lengths Γ x) (h : VectorAccess v Γ) :
    VectorReads (perm z) (fun i => regular (x i) (z i)) v Γ := by
  intro β Δ e inc y hy
  refine ⟨(h inc y hy).1,?_⟩
  apply pointMatches _ (d.total.weaken inc)
  intro γ Λ j inj g hg
  have c : Inclusion Γ Λ (e ∘ j) := by
    obtain ⟨a,ha⟩ := inc
    obtain ⟨b,hb⟩ := inj
    exact ⟨b ∘ a,fun k i => (hb _ _).trans (ha _ _)⟩
  have r := h c (fun i => y (j i)) (hy.weaken inj)
  exact r.2 (fun i => inMain (x (e (j i))) (z (e (j i))) (g i)) hg

def FormAccess (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ i, (globalHeavy (x (e i)).D).Forms, Word Δ (fun i => f (e i) (y i)) →
      Num Δ (fun i => @Fintype.card _ (forms (x (e i)).D
        (Main (x (e i)).D).subtype (main_names (x (e i)).D) (y i).1)) ∧
      ∀ g : ∀ i, Main (x (e i)).D, Scan.Table Δ (fun i => (x (e i)).fullAction (g i).val) →
        Num Δ (fun i => bit (g i ∈ (globalHeavy (x (e i)).D).atForm (y i)))

theorem formMatches (d : Lengths Γ x) (h : FormAccess f Γ) :
    FormReads (perm z) (fun i => regular (x i) (z i)) f Γ := by
  intro β Δ e inc y hy
  refine ⟨(h inc y hy).1,?_⟩
  apply pointMatches _ (d.total.weaken inc)
  intro γ Λ j inj g hg
  have c : Inclusion Γ Λ (e ∘ j) := by
    obtain ⟨a,ha⟩ := inc
    obtain ⟨b,hb⟩ := inj
    exact ⟨b ∘ a,fun k i => (hb _ _).trans (ha _ _)⟩
  have r := h c (fun i => y (j i)) (hy.weaken inj)
  exact r.2 (fun i => inMain (x (e (j i))) (z (e (j i))) (g i)) hg

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
