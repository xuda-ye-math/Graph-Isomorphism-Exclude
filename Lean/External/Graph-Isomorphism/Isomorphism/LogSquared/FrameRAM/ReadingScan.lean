module

public import Isomorphism.LogSquared.FrameRAM.ReadingSelect

@[expose] public section

/-! # Scan one list once its hit and common-target tests are available -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Affine.Chart.Letters
open GI.LogSquared.Wide.Wire.CosetPlay
namespace Readings
variable {X Y : α → Type} [∀ i, DecidableEq (Y i)] {n : α → ℕ}
    (f : ∀ i, X i → Option (Y i)) (xs : ∀ i, List (X i)) (v : ∀ i, X i → Perm (n i))
    (hn : Num Γ n) (hv : PermList Γ (fun i => (xs i).map (v i)))

omit [∀ i, DecidableEq (Y i)] in
def Hits (Γ : Formula.Context α) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x : ∀ i, X (e i), Scan.Table Δ (fun i => v (e i) (x i)) →
    Num Δ (fun i => bit ((f (e i) (x i)).isSome = true))

include hn hv in
theorem scan (hit : Hits (Γ := Γ) (f := f) (v := v))
    (same : Comparable (Γ := Γ) (f := f) (v := v)) :
    PermList Γ (fun i => (selected (f i) (xs i)).map (v i)) := by
  let m := fun i => (xs i).length
  have inc : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have h := hit inc (fun z => (xs z.1).get z.2) (Atom.Probe.entries (l := xs) (f := v) hv hn)
  exact selection f xs v hn (liveList f xs v hn hv h) same

end Readings

end GI.LogSquared.FrameRAM
end
