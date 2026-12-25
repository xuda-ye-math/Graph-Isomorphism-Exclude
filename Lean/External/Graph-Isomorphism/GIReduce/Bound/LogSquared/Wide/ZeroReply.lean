module

public import GIReduce.Bound.LogSquared.Wide.Zero

@[expose] public section

/-!
# One honest terminal call or one positive child

The zero case reads through the same truncated interface as the
initial scan. A positive child is charged by the recursive program.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
universe i k
variable {d w u a b m : ℕ} {j : Internal d} {c : Rules} {F : Frame j}

namespace Zero
open Stair
variable {v : Internal d} (H : Frame v) (hd : 5 ≤ d)
    (hz : H.taskMass = 0)

variable (S : Space F c u H) (w a : ℕ)

def ask (hz : H.taskMass = 0) (S : Space F c u H) (w a : ℕ) :
    Dialogue F c w u v.Reply :=
  .ask (packet H hd hz S w) fun z =>
    let t := v.single hd
    let r := t.fromTop (route H hd) ((question H hd).read z)
    .charge (fee H hd a r.visits) (.done (v.recoverSingle hd (t.finishPairs r)))

variable (f : Inputs F c w u)

theorem correct (hf : Checks f (ask H hd hz S w a)) :
    v.Good ((ask H hd hz S w a).run f) := by
  have hx := hf (packet H hd hz S w) (List.mem_cons_self ..)
  exact v.recoverSingle_good hd _ ((v.single hd).fromTop_good (route H hd)
    ((question H hd).read_good _ hx).1).1

theorem priced : (ask H hd hz S w a).localCost f ≤
    LogSquaredBudget a (Stair.price a) v.measure d := by
  simp only [ask,Query.localCost,Nat.add_zero]
  exact bound H hd a ((v.single hd).fromTop_visits _ _)

variable {w} {B : Branch.{i,k,0}} {x : B.Node}
    (go : B.Calls (reply (F := F) (c := c) (w := w) (u := u)) x)

def choose (S : Space F c u H) (hd : 5 ≤ d) (a : ℕ)
    (port : 0 < H.taskMass → B.Port x v.Reply v.Good H.taskMass) :
    Fragment go v.Reply v.Good True H.taskMass 0
      (LogSquaredBudget a (Stair.price a) v.measure d) 1 :=
  if h : H.taskMass = 0 then
    Fragment.terminal go (ask H hd h S w a) (fun f _ => correct H hd h S w a f)
      (fun f _ => priced H hd h S w a f) (fun _ _ => le_rfl)
  else
    direct go (port (Nat.pos_of_ne_zero h)) True _ _ _

end Zero
end GI.LogSquared.Wide
end
