module

public import Isomorphism.SingleExponential.Chief.Mixed.Visit
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Calls
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Decode
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Local.Size

@[expose] public section

/-!
# One physical frame for each retained weighted state
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential

open Formula Image GI.RAM.ShortRead
open GI.Position GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Auxiliary.SingleExponential Mixed.Cover

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job} {aux : Solver}

structure Visible (aux : Solver) (Γ : Context α) (x : α → Job) : Prop where
  valid : ∀ i, Valid aux (x i)
  visible : Prime.Visible Γ (fun i => (x i).x)
  counters : Counters Γ x

namespace Visible

variable (h : Visible aux Γ x)
include h

theorem pull (e : β → α) (k : Γ.Key → Δ.Key) (he : ∀ j i, Δ.val (k j) i = Γ.val j (e i)) :
    Visible aux Δ (x ∘ e) :=
  ⟨fun i => h.valid (e i),h.visible.pull e k he,h.counters.pull e k he⟩

theorem panel : Panel Γ x :=
  ⟨⟨h.visible.display,h.visible.exposed⟩,fun i => (h.valid i).tracked⟩

theorem cell (i k : ∀ b, (x b).Index) (hi : Num Γ (fun b => (i b).val))
    (hk : Num Γ (fun b => (k b).val)) : Cell aux Γ x i k := by
  have vs : Shown Γ (fun b => board (x b).x.a) (fun b => (x b).row (i b)) :=
    Archive.Visible.get h.panel.rows i hi
  exact ⟨fun b => (h.valid b).chosen,fun b => (h.valid b).tracked,
    fun b => (h.valid b).regular,fun b => (h.valid b).faithful,
    fun b => (h.valid b).genuine,h.visible,vs,Archive.Visible.get h.panel.rows k hk,
    h.counters.cap i vs,h.counters.cut i vs,h.counters.jobs i vs h.visible.display.parameter⟩

theorem entries (a : Cells aux) : Entries Γ x Job.packet := by
  refine ⟨Archive.Visible.count h.panel.rows,?_⟩
  intro β Δ e k he i j hi hj
  have z := (h.pull (Δ := Δ) e k he).cell i j hi hj
  exact ⟨a.collect z,a.resolve z⟩

theorem actions (a : Cells aux) : Actions Γ x Job.packet :=
  ⟨h.visible.total,h.entries a,h.panel.merge,RestoreRAM.restored h.visible⟩

end Visible

theorem fits {r : Job} (hr : r.tracked) :
    (machine Job.packet).Fits r (Mail.limit (Cut.envelope r.x) + Local.replyWidth r.width) := by
  intro x v
  obtain ⟨_,e,hd,_⟩ := inherited hr v
  have hw : x.width ≤ r.width := Nat.add_le_add hd (congrArg Prime.Base.b e).le
  have h := Local.short_size x.act (EqualizerRAM.actual_faithful x.N.R x.B.v)
    x.plan.answer x.plan.short hw
  exact ⟨(small hr x v).trans (Nat.le_add_right _ _),h.trans (Nat.le_add_left _ _)⟩

theorem solve (a : Cells aux) (h : Visible aux Γ x) (hd : ∀ i, (x i).N.degree = (x i).A.W.D)
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
      (∀ j i, Δ.val (k j) i = Γ.val j (e i)) →
      ∀ y : β → Job, (∀ i, (machine Job.packet).Visit (x (e i)) (y i)) →
      Word Δ (fun i => (y i).packet) → Visible aux Δ y) :
    Word Γ (fun i => (x i).answer) := by
  have ready : (machine Job.packet).Handles Γ x := by
    apply handles
    intro β Δ e k he y hy w
    exact (step (Δ := Δ) e k he y hy w).actions a
  obtain ⟨c,hc,room⟩ := h.counters.room
  have request : ∀ i, (x i).work ≤ c i :=
    fun i => ((x i).requests (h.valid i).tracked (hd i)).trans (room i)
  exact ready.run (Mail.packet_of_visible h.visible) hc request
    ((Cut.capacity h.visible).add (Local.reply_width h.visible.total))
    (fun i => fits (h.valid i).tracked)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SingleExponential
