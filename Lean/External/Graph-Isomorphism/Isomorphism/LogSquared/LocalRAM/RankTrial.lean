module

public import Isomorphism.LogSquared.LocalRAM.RankCommon

@[expose] public section

/-! # The common trial at an actual successful stopping state -/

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
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

namespace Run

variable {r : ℕ} (x : Run r) (l : x.Ready) (ok : x.system.Correct l)

abbrev display :=
  x.R.common_displayed (x.ord x.main) x.main.factors x.main.outer_estimates (x.s.contains x.w)
    x.B (x.s.right_aligned x.w) l.packet.C l.first l.second ok.first_top ok.second_top

abbrev comparison := (l.packet.C.compare (x.cuts l) l.first l.second ok.first_top ok.second_top
    (x.display l ok))

theorem comp_eq :
    x.R.commonTrial (x.ord x.main) x.main.factors x.main.outer_estimates (x.s.contains x.w)
      x.B (x.s.right_aligned x.w) l.packet.C l.first l.second = x.comparison l ok := by
  have hu := (l.packet.C.numbered.topTest_iff _ _).mpr ok.first_top
  have hv := (l.packet.C.numbered.topTest_iff _ _).mpr ok.second_top
  simp only [RowSource.commonTrial,dite_eq_left hu,dite_eq_left hv]

theorem fits : Joined.Small x.y.F r (x.comparison l ok) := by
  rw [← x.comp_eq l ok]
  exact Joined.common x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
    x.B (x.s.right_aligned x.w) l.packet.C l.first l.second

abbrev actual := x.toDesk.solve x.main (x.comparison l ok) (x.fits l ok)

theorem actual_eq : x.actual l ok = x.process l := by
  unfold actual process
  simp only [x.comp_eq l ok]

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (l : ∀ i, (x i).Ready)
    (hw : Word Γ (fun i => (x i).wire.ready (l i)))
include hw
variable (h : Row.LongBasis Γ (fun i => (x i).row))
include h
variable 
    (ports : Ports Γ x)
include ports

theorem actual (ok : ∀ i, (x i).system.Correct (l i)) :
    Plays Γ (fun i => (x i).port.log ((x i).actual (l i) (ok i)))
      (fun i => QuarticJoined.reply (l i).packet.C.host
        ((x i).port.output ((x i).actual (l i) (ok i)))) := by
  have a := commonAction (x := x) l hw h ports
  have b := (shifts (x := x) l hw h).1
  let u := fun i => (l i).first.rep
  let v := fun i => (l i).packet.C.synchronize (l i).first (l i).second
  exact firstBlock ports.main (fun i => (x i).toDesk) ports.tables ports.good
    (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).first (ok i).first_top)
    (fun i => (l i).packet.C.board ((x i).cuts (l i)) (l i).second (ok i).second_top)
    (fun i => (l i).packet.C.subgroupNumbering (l i).first)
    (fun i => (l i).packet.C.subgroupNumbering (l i).second)
    (fun i => (l i).packet.C.numbered) (fun i => (x i).display (l i) (ok i))
    (fun i => ((x i).cuts (l i)).original (u i)) (fun i => ((x i).cuts (l i)).original (v i))
    (commonPanels (x := x) l hw h ports ok) (a.element u b)
    (a.element v (synchronized (x := x) l hw h))
    (fun i => (l i).packet.C.host) u b
    (fun i => (listGroup (l i).first.generators).subtype) (firstColumn (x := x) l hw h)
    (fun i => (x i).fits (l i) (ok i))

theorem process (eq : ∀ i, (x i).settled = some (l i)) :
    Plays Γ (fun i => (x i).port.log ((x i).process (l i)))
      (fun i => QuarticJoined.reply (l i).packet.C.host
        ((x i).port.output ((x i).process (l i)))) := by
  let ok := fun i => (x i).settled_correct (ports.good i)
    (l i) (eq i)
  exact (actual (x := x) l hw h ports ok).congr
    (fun i => congrArg (x i).port.log ((x i).actual_eq (l i) (ok i)))
    (fun i => congrArg (fun y => QuarticJoined.reply (l i).packet.C.host ((x i).port.output y))
      ((x i).actual_eq (l i) (ok i)))

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
