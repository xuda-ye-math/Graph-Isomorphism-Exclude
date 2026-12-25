module

public import Isomorphism.LogSquared.LocalRAM.SweepTests
public import Isomorphism.First.Quartic.Ordinary.RowRank.Play

@[expose] public section

/-! # Visible rank state and its uniform header -/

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

structure Run (e : ℕ) extends Visit e where
  main : GI.CFSG

namespace Run
variable {e : ℕ} (x : Run e)

abbrev left := x.toVisit.left x.main
abbrev right := x.toVisit.right x.main
abbrev seed := x.toVisit.seed x.main
abbrev initial := x.toVisit.initial x.main
abbrev fee := x.station.fee

end Run

variable {r : ℕ} {α : Type} {Γ : Context α} {x : α → Run r}

structure Ports (Γ : Context α) (x : α → Run r) : Prop where
  main : GI.CFSG
  tables : TablesPlay Γ (fun i => (x i).port)
  good : ∀ i q, Wide.valid q ((x i).port.f q)
  visible : Visible Γ (fun i => (x i).row)
  scale : Num Γ (fun i => (Scales.mk (x i).y.d).P)

theorem Ports.pull (p : Ports Γ x) {β : Type} {Δ : Context β} {f : β → α}
    (inc : Inclusion Γ Δ f) : Ports Δ (fun i => x (f i)) :=
  ⟨p.main,TablesPlay.pull (x := fun i => (x i).port) p.tables f inc,fun i => p.good (f i),p.visible.weaken inc,p.scale.weaken inc⟩

theorem Ports.reindex (p : Ports Γ x) {β : Type} (f : β → α) :
    Ports (Γ.reindex f) (fun i => x (f i)) := p.pull ⟨id,fun _ _ => rfl⟩

namespace Run

variable {r : ℕ} (x : Run r)

abbrev layout := QuarticJoined.Layout.ofSides x.A x.B
abbrev header := x.layout.header []
abbrev wire := QuarticJoined.data x.header x.A x.B x.u
abbrev Progress := Sum (Option x.Ready) x.Packet

end Run

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {x : α → Run r}
    (h : Row.LongBasis Γ (fun i => (x i).row))
include h

theorem header_word : Word Γ (fun i => (x i).header) := by
  have k := h.panel
  let n := fun i => (x i).layout.n
  have ho := (k.liftFin n).owner Sigma.snd (Num.finIndex Γ n)
  have hw := Restrict.vector_word (c := fun _ => Codec.nat)
    (f := fun i => (x i).layout.owner) k.marks ho.put
  exact (Fields.frame_word k.topDegree.put).append ((Fields.frame_word k.marks.put).append
    ((Fields.frame_word k.rows.put).append ((Fields.frame_word hw).append (Word.const Γ []))))

theorem layout :
    QuarticJoined.Layout.Display Γ (fun i => (x i).layout) (fun _ => []) :=
  QuarticJoined.Layout.display (header_word (x := x) h)

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
