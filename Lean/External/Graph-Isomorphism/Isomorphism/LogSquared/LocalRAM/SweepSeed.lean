module

public import Isomorphism.LogSquared.LocalRAM.SweepEarly

@[expose] public section

/-! # The early seed is the actual focused dialogue at an address -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common

namespace Station

variable {e : ℕ} {y : Wire.Job} (a : Station y e) (main : GI.CFSG)

abbrev Long := ∀ x : Row, Option x.longState → Script → Prop

def seeds (late : Long) : Seeds where
  short x b l := ∃ (z : y.OrdinaryAt e) (p : (Wire.Job.asInput z).Pair),
    x = row z p ∧
    l = a.port.log (a.first main z p) ∧
    x.shortCode b = (row z p).shortCode (a.port.output (a.first main z p))
  long := late

theorem actual (late : Long) (z : y.OrdinaryAt e) (p : (Wire.Job.asInput z).Pair) :
    (a.seeds main late).short (row z p) (a.port.output (a.first main z p))
      (a.port.log (a.first main z p)) :=
  ⟨z,p,rfl,rfl,rfl⟩

variable {α : Type} {Γ : Formula.Context α}
    {Y : α → Wire.Job} (A : ∀ i, Station (Y i) e) (L : α → Long)

theorem short (hy : Wire.Job.Reads Γ Y)
    (tables : TablesPlay Γ (fun i => (A i).port))
    (ok : ∀ i q, Wide.valid q ((A i).f q))
    {β : Type} {Δ : Context β} {g : β → α} (inc : Inclusion Γ Δ g)
    (x : β → Row) (v : Visible Δ x) (b : ∀ i, Option (x i).shortState) (l : β → Script)
    (h : ∀ i, ((A (g i)).seeds main (L (g i))).short (x i) (b i) (l i)) :
    Plays Δ l (fun i => (x i).shortCode (b i)) := by
  choose z p hx hl hv using h
  have vis : Visible Δ (fun i => row (z i) (p i)) := (funext hx : x = _ ) ▸ v
  have play := start main (fun i => A (g i)) z p vis (hy.scale.weaken inc)
    (tables.pull g inc) (fun i => ok (g i))
  exact play.congr (fun i => (hl i).symm) (fun i => (hv i).symm)

end Station

end GI.LogSquared.Wide.Wire.Sweep
end
