module

public import Isomorphism.LogSquared.PrincipalRAM.Seen
public import Isomorphism.LogSquared.PrincipalRAM.Replay

@[expose] public section

/-! # Uniform principal replay from leaf fields and the installed table interface -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
attribute [local instance] Task.typeDecidable Task.typeFintype
open Layers
variable {ι : Type} {d : ι → ℕ} {C : ι → LivePlay.Contracts} {rest : ι → Bits}
    {p : α → LivePlay.Site d C} (h : RawPlay.Read Γ p rest)
    (ha : ∀ i, ¬ (p i).only)
    (v : ∀ i, (p i).q.frame.V) (hv : ∀ i, (p i).q.job.origin = some (v i))
    (row : Word Γ (fun i => GI.RAM.Quartic.Elimination.row (p i).q.frame.coords.tests (v i)))

set_option maxHeartbeats 350000 in
include h ha row in
theorem play (port : α → Sweep.Port) (tables : Sweep.TablesPlay Γ port)
    (ok : ∀ i, atPort (port i) (p i).v.x (p i).job (v i) (hv i) (p i).a (p i).s) :
    Plays Γ (fun i => (p i).s) (fun i => (p i).output) := by
  let u := fun i => start (p i) (ha i) (v i) (hv i)
  choose D ans log using fun i => supplied (ha i) (v i) (hv i) (port i) (ok i)
  let d := fun i => recover (u i) (D i)
  have game : Plays Γ (fun i => (d i).trace (u i).program)
      (fun i => (u i).answer (d i)) :=
    (seen h ha v hv row).playStamped d tables (fun i => (D i).valid)
  apply game.congr
  · exact fun i => (log i).symm
  · intro i
    exact congrArg (Jobs.vectorReply (p i).q.frame) (ans i).symm

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
end
