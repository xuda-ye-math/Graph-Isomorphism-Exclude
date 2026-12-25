module

public import Isomorphism.LogSquared.CentralRAM.Dispatch

@[expose] public section

/-! # Pass to the next node, or read the terminal record -/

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
variable (hk : Word Γ (fun i => (q i).state)) (hw : Word Γ (fun i => (q i).written main r))

theorem onMore (ht : (z.written main r).headD false = false) :
    ∃ A, z.chosen main r = .more A := by
  cases e : z.chosen main r <;> simp [written,e,opcode] at ht ⊢

theorem onStop (ht : (z.written main r).headD false = true) :
    z.ended main r := by
  unfold ended
  cases e : z.chosen main r <;> simp [written,e,opcode] at ht ⊢

include hw in
theorem childRows (A : ∀ i, (q i).Test r) (e : ∀ i, (q i).chosen main r = .more (A i)) :
    Word Γ (fun i => ((q i).advance main r).state) ∧ Word Γ (fun i => layer (A i)) := by
  apply readPair
  apply (strip hw).congr
  intro i
  rw [written,advance,e]
  rfl

include h hk in
theorem progress : Word Γ (fun i => ((q i).advance main r).state) := by
  have t := write main r h hk
  apply branch t
  · intro β f hf
    apply (hk.reindex f).congr
    intro i
    obtain ⟨y,e⟩ := onStop main r _ (hf i)
    rw [advance,e]
    rfl
  · intro β f hf
    choose A e using fun i => onMore main r _ (hf i)
    exact (childRows main r (q := fun i => q (f i)) (t.reindex f) A e).1

include h hk in
theorem finish (ht : ∀ i, (q i).ended main r) :
    Word Γ (fun i => (q i).answer main r) := by
  apply (strip (write main r h hk)).congr
  intro i
  obtain ⟨y,e⟩ := ht i
  rw [stopped main r _ y e]
  rfl

end Position

end GI.LogSquared.CentralRAM
end
