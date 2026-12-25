module

public import Isomorphism.LogSquared.LinearRAM.Events
public import Isomorphism.LogSquared.MarkedRAM.Contract

@[expose] public section

/-! # The unique optional child and its full reply -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z


open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl
open GI.Vector.Affine (Principal)
open GI.Quartic.Large.Linear
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

variable {g : Internal x.d} {H : Frame g} (q : Item H x.hd)
    (y : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)
    (r : Active.Mark q y)
    (L : Active.Ports q y hn r z N.X) (fee : ℕ)

local notation "sup" => x.supply P f e
local notation "take" => ticket N h E P f e z
local notation "kept" => anchor N h extra

def slip {d : ℕ} {hd : 5 ≤ d} {g : Internal d} {H : Frame g}
    (q : Item H hd) (y : q.task.leaf.job.Seed) (r : Active.Mark q y) (m : ℕ) (a : Active.Question q y r) (c : a.Reply) : Script :=
  [(true :: true :: false :: (MarkedChart.payload m q y r a).input,
    Jobs.response (Active.Cover q y r).subtype c)]

def delivery (p : q.task.OrbitPair H y) (v : q.Reply) (s : Script) : Prop :=
  ∃ c : GI.Tables.Answer (Active.Cover q y r), v = Active.answer q y r p c ∧
    s = (Active.question q y r p).toList.flatMap (fun t => slip q y r x.j.measure t c)

structure Channel : Prop where
  retain : ∀ t ht, kept (nodeAt N h z (L t ht))
  exact : ∀ t ht, take (L t ht) =
    slip q y r x.j.measure t (cast (L t ht).result ((go (L t ht).child).run sup))

variable (p : q.task.OrbitPair H y) (hp : q.task.OrbitShort H y p)

private theorem cases_option {α : Type} {β : Sort _} {v : Option α} {Q : β → Prop}
    {n : v = none → β} {s : ∀ a, v = some a → β}
    (hn : ∀ h, Q (n h)) (hs : ∀ a h, Q (s a h)) :
    Q (Option.casesOn (motive := fun t => v = t → β) v n s rfl) := by
  cases v with
  | none => exact hn rfl
  | some a => exact hs a rfl

private theorem move {α : Type} {β : Sort _} {i j k : α}
    (p : k = i → β) (h : i = j) (g : k = j) :
    Eq.ndrec (motive := fun v => k = v → β) p h g = p (g.trans h.symm) := by
  cases h
  rfl

theorem visit (k : Channel N h E P f e z extra q y hn r L) :
    Supported N h E P f e z extra (Active.visit go q y hn r p hp L fee)
      (delivery (x := x) q y r p) := by
  unfold Active.visit
  apply cases_option (v := Active.question q y r p) (β := Active.Post go q y p fee)
    (Q := fun D => Supported N h E P f e z extra D (delivery (x := x) q y r p))
  · intro hv
    simp only [move]
    refine ⟨fun _ hh => False.elim (List.not_mem_nil hh),[],Local.Record.nil,none,rfl,?_⟩
    rw [hv]
    rfl
  · intro t hv
    simp only [move]
    let ht := Active.fits q y r p hp t hv
    let w := L t ht
    refine ⟨?_,take w,?_,cast w.result ((go w.child).run sup),?_,?_⟩
    · intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact k.retain t ht
    · apply Local.Reports.price
      apply Local.Reports.finish
      exact Local.direct_reports w
    · simp only [Fragment.price,Fragment.finish,Wide.direct,Query.run_bind,Query.run,w]
      rfl
    · rw [hv]
      simpa only [Option.toList,List.flatMap_cons,List.flatMap_nil,List.append_nil] using k.exact t ht

end GI.LogSquared.Wide.Wire.LinearPlay
end
