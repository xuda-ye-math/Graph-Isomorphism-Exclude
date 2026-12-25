module

public import Isomorphism.LogSquared.PayloadRAM.Pieces
public import Isomorphism.LogSquared.CoreRAM.Program
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Scene

@[expose] public section

/-! # An active, ordered vector packet and its selected split -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3400
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.LogSquared.Wide.Wire.Payload (Host)
open GI.LogSquared.Wide.VectorEntry.Carrier (atJob pairQuery)

open GI.LogSquared.Wide

structure Slot {e : ℕ} (a : Host e) (z : a.extra.Job) where
  job : VectorEntry.Child a.x.F e
  label : a.tree.label (.inr z) = job.problem.profile.label
  mass : a.tree.mass (.inr z) = job.problem.profile.mass
  finish : job.frame.Raw → a.extra.Reply z
  sound : ∀ r, job.pair.Good r → a.extra.Good z (finish r)
  input : (atJob z).word = (pairQuery job).word
  output : ∀ r, (atJob z).output (finish r) = vectorReply job.frame r
  ordered : job.frame.points.Nodup

structure Scene where
  main : GI.CFSG
  e : ℕ
  a : Host e
  z : a.extra.Job
  c : Slot a z
  fee : ℕ
  r : c.job.problem.Restriction
  selected : c.job.problem.findCore = .inr r

namespace Scene
variable (x : Scene)
abbrev d := x.a.x.d
abbrev hd := x.a.x.hd
abbrev parent := pairQuery x.c.job
abbrev N := x.c.job.frame
abbrev A := x.c.job.problem
abbrev pair := x.c.job.pair
abbrev T := x.r.branch
abbrev b := x.T.b
abbrev S := x.T.system
abbrev I := Fin x.b
abbrev base : x.I := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) x.T.many⟩
abbrev matrices := List.ofFn (fun i : x.I => linearRows x.N (x.S.cut i))

end Scene

structure Input {α : Type} (Γ : Formula.Context α) (x : α → Scene) : Prop where
  data : Jobs.Transport.Data Γ (fun i => (x i).parent)
  cuts : Word Γ (fun i => Codec.nat.list.list.list.put (x i).matrices)

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j a, Δ.val (r j) a = Γ.val j (e a)) :
    Input Δ (fun i => x (e i)) :=
  ⟨Jobs.Transport.Data.of_word (h.data.word.pull e r he),h.cuts.pull e r he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => x (e i)) :=
  h.pull e id (fun _ _ => rfl)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
