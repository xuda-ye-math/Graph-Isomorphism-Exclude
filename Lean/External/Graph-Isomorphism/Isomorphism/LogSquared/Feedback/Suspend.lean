module

public import Isomorphism.LogSquared.Feedback.Advance
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Suspending a caller across a complete child execution

The first free high register holds the caller's history. The next one
is scratch while unpacking or packing. The child may use that scratch
register but must return it empty.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.CoreRAM

def Clean (s : State) := s.reg 2 = [] ∧ s.reg 3 = [] ∧ s.reg 4 = []

def invoke (k : ℕ) (child : Program) : Program :=
  .seq (.op (.pop 0)) (.seq (Driver.restore (30+k) 0 (31+k))
    (.seq child (Driver.save (30+k) 0 (31+k))))

def Charge (child : Program) (k : ℕ) (u v : Bits) (n : ℕ) : Prop :=
  ∀ s : State, high k s → Clean s → RunsTo child (s.set 0 u) (s.set 0 v) n

variable {k : ℕ} {s : State} {child : Program} {u v : Bits} {n : ℕ}

theorem suspend (h : high k s) (hc : Clean s) (w : Bits)
    (c : Charge child (k+1) u v n) :
    RunsTo (invoke k child) (s.set 0 (true :: (Driver.frame w ++ u)))
      (s.set 0 (Deck.resumed w v)) (33*w.length+20+n) := by
  let i := 30+k
  let j := 31+k
  have hi : i ≠ 0 := by unfold i; omega
  have hj : j ≠ 0 := by unfold j; omega
  have hij : i ≠ j := by unfold i j; omega
  have empty := h i le_rfl
  have tmp : s.reg j = [] := h j (by unfold j; omega)
  have pop := Executes.op (s.set 0 (true :: (Driver.frame w ++ u))) (.pop 0)
  simp only [Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at pop
  have read := Driver.restore_exec (s.set 0 (Driver.frame w ++ u)) hi hij hj.symm w u
    (by simp [hi,empty]) (by simp [hj,tmp]) (State.set_here ..)
  rw [State.swap_set _ hi.symm,State.set_set] at read
  have run := c (s.set i w) (by
    intro a ha
    rw [State.set_other _ (show a ≠ i by unfold i; omega)]
    exact h _ (by omega)) (by
      unfold Clean at *
      simp only [State.set_other _ (show 2 ≠ i by unfold i; omega),
        State.set_other _ (show 3 ≠ i by unfold i; omega),
        State.set_other _ (show 4 ≠ i by unfold i; omega)]
      exact hc)
  have send := Driver.save_exec ((s.set i w).set 0 v) hi hij hj.symm w
    (by simp [hi]) (by simp [hj,hij.symm,tmp])
  rw [State.set_here,State.swap_set _ hi.symm,State.set_set,State.set_set,s.set_eq empty] at send
  exact (pop.within.seq (read.within.seq (run.seq send.within))).mono (by omega)

end GI.LogSquared.Feedback
end
