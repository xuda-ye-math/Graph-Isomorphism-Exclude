module

public import Isomorphism.LogSquared.ExplicitRAM.Bounds

@[expose] public section

/-!
# The exact remaining child contract of explicit transport

A single bit program implements the chosen valid replies on compact
intersections. It receives a degree header followed by the payload.
No bound on the group of the physical cover is used here.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Explicit.Wire

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Vector.Homogeneous.Terminal
open GI.Quartic.TableRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Endgame

open GI.LogSquared.Feedback

variable (main : GI.CFSG)

structure Service (k : ℕ) where
  code : Program
  a : ℕ
  b : ℕ
  reply : ∀ d, 5 ≤ d → Matching.Replies d
  good : ∀ d h (j : Internal d), j.Good (reply d h j)
  run : ∀ d h (j : Internal d), j.Compact →
    Charge code k (CoreRAM.header d j.payload.encode) (j.encodeReply (reply d h j))
      (LogSquaredBudget a b (d+j.measure) d)

structure Input extends Instance where
  hd : 5 ≤ d
  bound : GammaHat d C.denote

namespace Service

variable {k : ℕ} (S : Service (k+1))

def job (i : Input) : Job where
  toInstance := i.toInstance
  hd := i.hd
  bound := i.bound
  f := S.reply i.d i.hd
  good := S.good i.d i.hd

def costs (i : Input) := LogSquaredBudget S.a (13*S.b) (S.job i).N i.d

theorem calls (i : Input) :
    ((S.job i).deck main).children S.code k (S.costs i) := by
  let x := S.job i
  intro z hz
  rw [Job.log_eq] at hz
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hj,ht⟩ := x.shape main j h
  intro s hs clean
  exact (S.run i.d i.hd j hj.compact s hs clean).mono (Whole.lift_rate ht)

end Service

end GI.LogSquared.Explicit.Wire
end
