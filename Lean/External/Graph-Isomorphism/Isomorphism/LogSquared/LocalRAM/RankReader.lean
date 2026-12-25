module

public import Isomorphism.LogSquared.LocalRAM.RankResume

@[expose] public section

/-! # A single row reader for the original and duplicated frames -/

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
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular

structure Address (y : Wire.Job) (e : ℕ) where
  z : y.OrdinaryAt e
  j : Internal y.d
  F : Frame j
  entry : z.frame.Entry F
  he : F.Exact
  pair : GeneratorCoset (j.cover.group × j.cover.group)



namespace Station
variable {e : ℕ} {y : Wire.Job} (a : Station y e) (main : GI.CFSG)

def atRow (t : Address y e) : Rank.Run e :=
  ⟨⟨⟨y,a,t.z,t.j,t.F,t.entry⟩,t.he,t.pair⟩,main⟩

def expanded : Long := fun x b l =>
  ∃ (t : Address y e) (s : Script), x = (a.atRow main t).row ∧
    l = (a.atRow main t).script ++ s ∧
    (a.atRow main t).returns (a.atRow main t).arrived (x.longCode b) s

abbrev requests := a.seeds main (a.expanded main)

variable {α : Type} {Γ : Formula.Context α}
    {Y : α → Wire.Job} (A : ∀ i, Station (Y i) e)
    (hy : Wire.Job.Reads Γ Y)
    (tables : TablesPlay Γ (fun i => (A i).port))
    (ok : ∀ i q, Wide.valid q ((A i).f q))
include hy tables ok

theorem late : Expanded main Γ Y (fun i => (A i).expanded main) := by
  intro β Δ g inc x vis _ _ b l h
  choose t s hx hl hr using h
  let X := fun i => (A (g i)).atRow main (t i)
  have v : Visible Δ (fun i => (X i).row) := (funext hx : x = _) ▸ vis
  have p : Rank.Ports Δ X := ⟨main,tables.pull g inc,fun i => ok (g i),v,hy.scale.weaken inc⟩
  exact (Rank.replay (x := X) hy inc (fun _ => rfl) p s
    (fun i => (x i).longCode (b i)) hr).congr (fun i => (hl i).symm) (fun _ => rfl)

theorem rows : Reader main Γ Y (fun i => (A i).requests main) :=
  reader main A (fun i => (A i).expanded main) hy tables ok (late main A hy tables ok)

end Station

end GI.LogSquared.Wide.Wire.Sweep
end
