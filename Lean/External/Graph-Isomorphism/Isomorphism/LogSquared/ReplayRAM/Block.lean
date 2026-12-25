module

public import Isomorphism.LogSquared.ReplayRAM.Gate

@[expose] public section

/-! # Charge all intervening local turns before the next stack operation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Gate

variable {ok : Trace → Prop} {k : ℕ} (G : Gate ok k) (c : Program)

def loop : Program :=
  .loop (.top 0) (.seq (invoke (k+1) c) (.seq G.more G.turn))

def body := G.turn.seq ((G.loop c).seq (.op (.pop 0)))
def first := G.init.seq (G.body c)
def next := G.more.seq (G.body c)

def readCost (x : Trace) := G.C*x.full.space^G.e
def addCost (x : Trace) := G.D*(3*x.full.space+3)^G.g
def initCost (x : Trace) := LogSquaredBudget G.a G.b x.body.length x.d

def rate (x : Trace) (n : ℕ) :=
  33*x.full.space+24+n+G.addCost x+G.readCost x

def fee (x : Trace) (n : ℕ) :=
  x.full.space + G.initCost x + G.addCost x + G.readCost x +
    x.events.length * G.rate x n + 10

def Service (k : ℕ) (c : Program) (x : Trace) (n : ℕ) : Prop :=
  ∀ q r, (⟨true,q,r⟩ : Event) ∈ x.events → Charge c (k+2) (header x.d q) r n

def Wait (x : Trace) (p l : List Event) (z : Bits) (n : ℕ) :=
  Charge (G.loop c) (k+1) (x.signal p l) (false :: z) (l.length * G.rate x n + 1)

variable {x : Trace} {n t : ℕ} {p l : List Event} {z : Bits}

theorem live (hx : ok x) (h : p ++ l = x.events) (w : G.Wait c x p l z n)
    (ht : G.fee x n ≤ t) {u : Bits} {m : ℕ} {a : Program}
    (start : Charge a (k+1) u (x.saved p) m) (bound : m ≤ G.initCost x + G.addCost x) :
    Charge (a.seq (G.body c)) (k+1) u z t := by
  intro s hs hc
  have pop := remove_zero s z
  have r := G.step x hx p l h s hs hc
  have b : l.length * G.rate x n ≤ x.events.length * G.rate x n := by
    apply Nat.mul_le_mul_right
    rw [← h,List.length_append]
    exact Nat.le_add_left _ _
  apply ((start s hs hc).seq (r.seq ((w s hs hc).seq pop.within))).mono
  unfold fee readCost at ht
  omega
where
  remove_zero (s : State) (u : Bits) :
      Executes (.op (.pop 0)) (s.set 0 (false :: u)) (s.set 0 u) 1 := by
    simpa only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] using
      Executes.op (s.set 0 (false :: u)) (.pop 0)
end Gate

end GI.LogSquared.Replay
end
