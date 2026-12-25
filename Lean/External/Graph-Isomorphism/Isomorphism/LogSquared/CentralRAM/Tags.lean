module

public import Isomorphism.LogSquared.CentralRAM.Path
public import GIMachine.Quartic.Affine.Inspect.Result

@[expose] public section

/-! # Branch and project an explicitly tagged tape -/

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

theorem flag {w : α → Bits} (hw : Word Γ w) :
    Num Γ (fun i => bit ((w i).headD false = true)) := by
  apply Word.congr (hw.iteTop (Num.const Γ 1).ones (Num.const Γ 0).ones)
  intro i
  dsimp only
  cases w i with
  | nil => rw [bit_false (by decide)]; rfl
  | cons b l =>
    cases b
    · rw [bit_false (by simp)]; rfl
    · rw [bit_true (by simp)]; rfl

theorem branch {w y : α → Bits} (hw : Word Γ w)
    (yes : ∀ {β : Type} (f : β → α), (∀ i, (w (f i)).headD false = true) →
      Word (Γ.reindex f) (fun i => y (f i)))
    (no : ∀ {β : Type} (f : β → α), (∀ i, (w (f i)).headD false = false) →
      Word (Γ.reindex f) (fun i => y (f i))) :
    Word Γ y := by
  apply cases_word (flag hw)
  · exact yes _ (fun i => i.property)
  · exact no _ (fun i => Bool.eq_false_iff.mpr i.property)

theorem addTag (b : Bool) {w : α → Bits} (hw : Word Γ w) :
    Word Γ (fun i => b :: w i) :=
  (Word.bit Γ b).append hw

theorem strip {w : α → Bits} (hw : Word Γ w) :
    Word Γ (fun i => (w i).drop 1) :=
  hw.drop (Num.const Γ 1)

/-- The search only reads the displayed affine data. In particular it works
when the auxiliary envelope exponent varies across the family. -/
structure ScanInput (Γ : Formula.Context α) {ix : α → ℕ} (v : ∀ i, Leaf (ix i)) : Prop where
  degree : Num Γ (fun i => (v i).d)
  scale : Num Γ (fun i => (Scales.mk (v i).d).P)
  data : GI.RAM.First.Quartic.Inflation.Affine.Data Γ (M := fun i => (v i).M)
    (fun i => (v i).u) (fun i => (v i).x)

theorem ScanInput.fixed {v : α → Leaf j} (h : reading Γ v) :
    ScanInput Γ (ix := fun _ => j) v := ⟨h.degree,h.scale,h.data⟩

theorem ScanInput.change {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v)
    {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    ScanInput Δ (fun i => v (e i)) :=
  ⟨h.degree.pull e r he,h.scale.pull e r he,h.data.pull e r he⟩

theorem reindexed {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v) {β : Type} (f : β → α) :
    ScanInput (Γ.reindex f) (fun i => v (f i)) :=
  ScanInput.change h f id (fun _ _ => rfl)

theorem nullRows {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v) :
    Word Γ (fun i => packedRows (v i).M.gens (fun _ => (1 : Perm 0))) := by
  apply Word.append (Word.const Γ (Codec.nat.put 0))
  exact Atom.Probe.mapTables (l := fun i => (v i).M.gens) (fun i _ => (1 : Perm 0))
    h.data.count (Scan.Table.identity (Num.const _ 0))

end GI.LogSquared.CentralRAM
end
