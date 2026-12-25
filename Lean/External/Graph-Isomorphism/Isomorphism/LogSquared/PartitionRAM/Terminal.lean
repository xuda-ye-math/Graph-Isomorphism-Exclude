module

public import Isomorphism.LogSquared.PartitionRAM.Rename

@[expose] public section

/-! # Supply the first frame with precisely the answers of the second pass -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.PartitionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.FrameTable GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Replay
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses Job Site Phase)

open GI.LogSquared.Replay.Assembly
variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

variable (v : Visit) (h : S.source.Active v)
local notation "t" => Faithful.terminal v.hd v.j h.size

def task : Job where
  d := v.d
  hd := v.hd
  j := (t).promote.toInternal
  compact := (t).promote.compact
  F := (t).frame
  exact := cut_exact t
  point := FrameTable.terminal_pointwise t
  site z :=
    let j := Wide.first z.val z.property.classOK
    let r := Wide.Wire.reply S.family S.proj S.f e v.d v.hd j
    ⟨fun _ _ _ => read z.val z.property.classOK r,
      fun _ _ _ _ => read_good z.val z.property.classOK r
        (Wide.Wire.correct S.family S.proj S.f e S.good v.d v.hd j)⟩

def target (z : (task S v h).Ask c w) : Mid c w e v :=
  asFirst v.hd e t (terminal_sharp v.hd h.size) h.size.le z

def plan := (task S v h).script S.family
def answer := (task S v h).responses S.proj S.f e
def order := (plan S v h).requests (answer S v h)

theorem restored :
    v.j.encodeReply ((t).recover ((plan S v h).run (answer S v h))) =
      (t).promote.encodeReply ((plan S v h).run (answer S v h)) :=
  Promotion.recover_word t _ (S.family.correct v.d v.hd _ (t).frame (cut_exact t)
    (answer S v h) (fun z _ => ((task S v h).site z).good _ _ _ S.good))

def Scripted : Prop :=
  ∀ (x : Visit) (a : S.source.Active x),
    S.cut x a = perform (S.family.use x.d x.hd) x.hd e
      (terminal x.hd x.j a.size) (terminal_sharp x.hd a.size) a.size.le

end GI.LogSquared.PartitionRAM
end
