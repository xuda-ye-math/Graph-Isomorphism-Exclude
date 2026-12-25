module

public import Isomorphism.LogSquared.LocalRAM.SweepFilter
public import Isomorphism.First.Quartic.Ordinary.RowPull.Projection

@[expose] public section

/-! # Reading the common subgroup and both representatives from a shared packet -/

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

namespace Visit

variable {r : ℕ} (x : Visit r)

abbrev Packet := x.A.Packet x.B x.u
abbrev Ready := x.A.Ready x.B x.u
abbrev packet (p : x.Packet) := QuarticJoined.present x.target p.value
abbrev host (p : x.Packet) := x.row.large.common p.C
abbrev π (p : x.Packet) := x.A.commonMap x.B p.value x.u p.inside

abbrev size := x.frame.degree + x.frame.markCount true

variable (main : GI.CFSG)
abbrev first : Half r := ⟨x,main,x.A,x.s.left_aligned x.w⟩
abbrev second : Half r := ⟨x,main,x.B,x.s.right_aligned x.w⟩

abbrev left (p : x.Packet) := x.toDesk.solve main
  (x.R.firstTrial (x.ord main) main.factors main.outer_estimates (x.s.contains x.w) x.A x.B (x.s.left_aligned x.w) p)
  (Joined.first main x.address x.entry x.R (x.ord main) (x.s.contains x.w)
    x.A x.B (x.s.left_aligned x.w) p)

abbrev right (p : x.Packet) := x.toDesk.solve main
  (x.R.secondTrial (x.ord main) main.factors main.outer_estimates (x.s.contains x.w) x.A x.B (x.s.right_aligned x.w) p)
  (Joined.second main x.address x.entry x.R (x.ord main) (x.s.contains x.w)
    x.A x.B (x.s.right_aligned x.w) p)

end Visit

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Visit r}
    (h : Row.LongBasis Γ (fun i => (x i).row))
    (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include h

theorem width : Num Γ (fun i => (x i).size) := h.panel.topDegree.add h.panel.marks

include hz

theorem packetData :
    PermList Γ (fun i => (z i).value.generators.map (x i).target.action) ∧
    Scan.Table Γ (fun i => (x i).target.action (z i).value.rep) :=
  Pullback.parts (fun i => (x i).target.action) (fun i => (z i).value)
    ((width (x := x) h).add (width (x := x) h)) hz

theorem common : Rows.Panel.Known Γ (fun i => (x i).host (z i)) :=
  h.panel.normalized (fun i => (x i).A) (fun i => (x i).B)
    (fun i => (z i).value) (packetData (x := x) h z hz).1

theorem targetColumn :
    Column Γ (fun i => (z i).C.host)
      (fun i => (x i).target.action.comp ((x i).π (z i))) := by
  have hc := common (x := x) h z hz
  let u := fun i => (z i).C.host.action
  exact ⟨hc.degree,hc.degree.add hc.degree,hc.cover,
    pairList u u (fun i => (z i).C.source) hc.degree hc.degree hc.cover hc.cover⟩

theorem representatives :
    Scan.Table Γ (fun i => (x i).A.presented.permutation (z i).value.rep.1) ∧
    Scan.Table Γ (fun i => (x i).B.presented.permutation (z i).value.rep.2) := by
  let u := fun i => (x i).A.presented.permutation.comp
    (MonoidHom.fst (x i).A.projection.hull (x i).B.projection.hull)
  let v := fun i => (x i).B.presented.permutation.comp
    (MonoidHom.snd (x i).A.projection.hull (x i).B.projection.hull)
  let l := fun i => (z i).value
  have hs := width (x := x) h
  obtain ⟨a,b⟩ := Rows.Paired.split u v l hs hz
  exact ⟨(Pullback.parts u l hs a).2,(Pullback.parts v l hs b).2⟩

end GI.LogSquared.Wide.Wire.Sweep
end
