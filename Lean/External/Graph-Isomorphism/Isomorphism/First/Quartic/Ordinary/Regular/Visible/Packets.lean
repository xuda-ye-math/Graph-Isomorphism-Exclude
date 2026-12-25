module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Packets
public import Isomorphism.First.Quartic.Ordinary.Residual.Visible

@[expose] public section

/-!
# Ordinary jobs carrying the action on the top

The upper and row requests include the same measured frame, with the
top action transmitted as a framed prefix. The elementary packet
already contains its own top images. No reply representation changes.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

variable {d k : ℕ} {hd : 5 ≤ d} {u : Internal d} {F : Frame u} {ht : F.Exact}

def visibleUpper (measure : ℕ) (G : Frame u) : Payload u.Reply :=
  ⟨Codec.nat.put measure ++ visiblePacket G,u.encodeReply⟩

namespace VisibleRows

variable {b : Bool} (measure : ℕ) (s : F.Stage b)
    (w : GeneratorCoset (u.cover.group × u.cover.group))

def input (F : Frame u) :=
  Driver.frame (Codec.nat.put measure ++ visiblePacket F) ++
    (Rows.code u.degree).put (Rows.value u.cover.group.subtype w)

def payload : Payload (Stage.Job.rows (s := s) w).Reply :=
  ⟨input measure w F,Rows.reply s w⟩

theorem input_injective (F : Frame u) :
    Function.Injective (fun w => input measure w F) := by
  intro p q e
  exact Rows.value_injective u.cover.group.subtype_injective
    ((Rows.code u.degree).injective (List.append_cancel_left e))

end VisibleRows

def visibleFormat : Format where
  rows := VisibleRows.payload
  affine := Large.Linear.Jobs.affinePacket

variable (E : Format) (measure : ℕ)

def Format.visibleLate : ∀ q : F.LateJob ht hd k, Payload q.Reply
  | .layer .upper => visibleUpper measure F.direct
  | .layer (.paired w y) => visibleUpper measure (F.paired ((F.lateStage ht).pack w y))
  | .layer (.rows w) => E.rows measure (F.lateStage ht) w
  | .affine q => E.affine measure q

def Format.visibleWord : ∀ q : F.Remaining ht hd k, Payload q.Reply
  | .direct q => E.visibleLate measure q
  | .rows w => E.rows measure (F.earlyStage ht) w
  | .double _ q => E.visibleLate measure q

def Format.visibleInput (q : F.Remaining ht hd k) :=
  (arm q).wrap (E.visibleWord measure q).input

def Format.visibleOutput (f : F.Services ht hd k) (q : F.Remaining ht hd k) :=
  (E.visibleWord measure q).reply (f q)

namespace Site

variable (a : Site) (m : ℕ) (c : Controller) (N : ℕ)

abbrev visible := a.W.visible a.R a.e a.t.rules

def VisibleLayers (m : ℕ) (E : Format) (c : Controller) (N : ℕ) : Prop :=
  ∃ n, Eval (schedule m a.d (E.visibleInput a.j.measure) (E.visibleOutput a.j.measure a.answer))
    c.layers.code (slot (regularVisible a.R a.y))
    (slot (a.y.job.encodeReply (a.stages.run a.answer))) a.path n ∧ n ≤ c.layers.fee N

def VisiblePerforms {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (route : Arm) (z : Payload α)
    (g : Branch.Fragment a.go α ok guard mass eqns work calls) : Prop :=
  Run a.visible a.P a.f a.node m a.d (c.arm route).code z.input (z.reply (g.body.run a.f))
    (g.visits a.f) (g.body.requests a.f) (c.layers.fee N) ((c.arm route).fee N)

def VisiblePart (q : a.Job) :=
  a.VisiblePerforms m c N (arm q) (visibleFormat.visibleWord a.j.measure q) (a.leg q)

theorem visible_run (hN : 1 ≤ N) (outer : a.VisibleLayers m visibleFormat c N)
    (sub : ∀ q ∈ a.path, a.VisiblePart m c N q) :
    a.visible.Local a.P a.f a.node m a.d c.combined.code
      (regularVisible a.R a.y) (c.combined.fee N) := by
  obtain ⟨n,run,hn⟩ := outer
  rw [← a.result] at run
  exact c.local_run (W := a.visible) (arm := fun q : a.Job => arm q)
    (input := fun q => (visibleFormat.visibleWord a.j.measure q).input)
    (output := visibleFormat.visibleOutput a.j.measure a.answer) hN run hn a.trace a.requests sub

end Site
end GI.Quartic.OrdinaryRAM.Regular

