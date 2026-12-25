module

public import Isomorphism.LogSquared.CentralRAM.Inspect

@[expose] public section

/-! # Reading the two control bits without a semantic oracle -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Position
variable (main : GI.CFSG) (r : ℕ) {u : Leaf j} (z : Position u)
variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} {q : ∀ i, Position (v i)} (h : ScanInput Γ v)
variable (hk : Word Γ (fun i => (q i).state)) (hw : Word Γ (fun i => (q i).report))

include h hk hw in
theorem active (ht : ∀ i, (q i).report.headD false = true) :
    Word Γ (fun i => (q i).written main r) := by
  apply branch (strip hw)
  · intro β f hf
    have chooseLayer (i : β) : ∃ A, (q (f i)).verdict = .perfect A := by
      have x := ht (f i)
      have y := hf i
      cases e : (q (f i)).verdict <;> simp [report,e,layerCode] at x y ⊢
    choose A e using chooseLayer
    exact onPerfect main r (reindexed h f) (hk.reindex f) (hw.reindex f) A e
  · intro β f hf
    have chooseLayer (i : β) : ∃ A, (q (f i)).verdict = .abelian A := by
      have x := ht (f i)
      have y := hf i
      cases e : (q (f i)).verdict <;> simp [report,e,layerCode] at x y ⊢
    choose A e using chooseLayer
    exact onAbelian main r (reindexed h f) (hk.reindex f) (hw.reindex f) A e

include h hw in
theorem quiet (ht : ∀ i, (q i).report.headD false = false) :
    Word Γ (fun i => (q i).written main r) := by
  apply branch (strip hw)
  · intro β f hf
    apply (addTag true (addTag false (strip (strip (hw.reindex f))))).congr
    intro i
    have x := ht (f i)
    have y := hf i
    rw [written,chosen]
    cases e : (q (f i)).verdict <;> simp [report,e,layerCode] at x y
    simp only [Function.comp_apply,report,e]
    rfl
  · intro β f hf
    apply (addTag true (addTag true (nullRows (reindexed h f)))).congr
    intro i
    have x := ht (f i)
    have y := hf i
    rw [written,chosen]
    cases e : (q (f i)).verdict <;> simp [report,e,layerCode] at x y
    rfl

include h hk in
theorem write : Word Γ (fun i => (q i).written main r) := by
  have t := inspect h hk
  apply branch t
  · intro β f hf
    exact active main r (reindexed h f) (hk.reindex f) (t.reindex f) hf
  · intro β f hf
    exact quiet main r (reindexed h f) (t.reindex f) hf

end Position

end GI.LogSquared.CentralRAM
end
