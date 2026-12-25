module

public import GIMachine.First.Matrix.Vector

@[expose] public section

/-!
# Generating an encoded square matrix from a uniform cell procedure
-/

namespace GI.RAM.First.Matrix

open WindowInput.Pair

variable {n c : ℕ} {p : Program} {α : Type}

def writeMatrix (p : Program) := write 8 (write 2 p)

def effort (n c : ℕ) := vectorFee n (vectorFee n c)

theorem writeMatrix_run (a : Codec α) (f : Fin n → Fin n → α) (s : State)
    (op : Cell s p (fun i j => a.put (f i j)) c) (hd : s.reg 25 = ones n)
    (h₂ : s.reg 2 = []) (h₃ : s.reg 3 = []) (h₅ : s.reg 5 = []) (h₈ : s.reg 8 = []) :
    RunsTo (writeMatrix p) s (s.set 1 (((a.vector n).vector n).put f ++ s.reg 1))
      (effort n c) := by
  apply write_run (a.vector n) f s hd h₃ h₅
  refine fill_run (fun i => (a.vector n).put (f i)) 8 (write 2 p) (vectorFee n c)
    (fun t => preserved s t ∧ t.reg 2 = []) (by decide) (by decide) (by decide) ?_ ?_
    s ⟨preserved.refl _,h₂⟩ h₈ hd h₅
  · intro u hu w v
    refine ⟨fun l hl hl' => ?_,by simp [hu.2]⟩
    rw [State.set_other _ hl',State.set_other _ (show l ≠ 1 by omega)]
    exact hu.1 l hl hl'
  · intro t ht i hi
    exact write_run a (f i) t ((ht.1 25 (by decide) (by decide)).trans hd)
      ((ht.1 3 (by decide) (by decide)).trans h₃) ((ht.1 5 (by decide) (by decide)).trans h₅)
      (row_run op t ht.1 i hi ht.2 hd h₅)

end GI.RAM.First.Matrix
