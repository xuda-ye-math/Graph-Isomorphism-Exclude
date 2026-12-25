module

public import Isomorphism.First.Quartic.Ordinary.ActiveCharges.Growth
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets
public import Isomorphism.First.Quartic.Ordinary.Elementary.Window
public import Isomorphism.First.Quartic.Ordinary.Elementary.Words

@[expose] public section

/-!
# Lengths at the visible elementary selector

Starting with a common bound on the initial word and the reached
replies, charge only the running time of the layer program. Neither
the size of an arbitrary equation nor the size of an arbitrary reply
is involved.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.Large.Linear

variable {a : Site} {m N M : ℕ} {c : Controller}

theorem Site.visible_input_length {E : Format} (layers : a.VisibleLayers m E c N)
    (start : (regularVisible a.R a.y).length ≤ M)
    (replies : ∀ z ∈ a.path, (E.visibleOutput a.j.measure a.answer z).length ≤ M)
    (q : a.Job) (hq : q ∈ a.path) :
    (E.visibleInput a.j.measure q).length ≤ M + c.layers.fee N := by
  obtain ⟨_,run,hn⟩ := layers
  exact (ActiveCharges.traceInput run start replies q hq).trans (Nat.add_le_add_left hn M)

theorem Site.visible_payload_length {E : Format} (layers : a.VisibleLayers m E c N)
    (start : (regularVisible a.R a.y).length ≤ M)
    (replies : ∀ z ∈ a.path, (E.visibleOutput a.j.measure a.answer z).length ≤ M)
    (q : a.Job) (hq : q ∈ a.path) :
    (E.visibleWord a.j.measure q).input.length ≤ M + c.layers.fee N := by
  apply le_trans _ (Site.visible_input_length layers start replies q hq)
  unfold Format.visibleInput
  cases arm q <;> exact Nat.le_add_right _ 2

namespace ElementaryControl

variable {x : Window a} {q : x.Question} (h : Live x q)
    (layers : a.VisibleLayers m visibleFormat c N)
    (start : (regularVisible a.R a.y).length ≤ M)
    (replies : ∀ z ∈ a.path, (visibleFormat.visibleOutput a.j.measure a.answer z).length ≤ M)

include h layers start replies

theorem Live.visible_packet_length :
    (Jobs.affinePacket a.j.measure q).input.length ≤ M + c.layers.fee N := by
  cases h with
  | direct y hy => exact Site.visible_payload_length layers start replies (.direct (.affine y)) hy
  | copy z y hy => exact Site.visible_payload_length layers start replies (.double z (.affine y)) hy

theorem Live.visible_body_length {b : Elementary.Branch q.request.task x.F}
    (hb : q.request.branch = b) :
    (body a.j.measure q b).length ≤ M + c.layers.fee N := by
  subst b
  have hh := h.visible_packet_length layers start replies
  rw [input] at hh
  apply le_trans _ hh
  cases mode q q.request.branch <;> simp only [Mode.tag,List.length_cons] <;> omega

end ElementaryControl
end GI.Quartic.OrdinaryRAM.Regular
