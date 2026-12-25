module

public import GIMachine.WindowInput.Pair.Grid
public import GIModel.Vector

@[expose] public section

/-!
# Two nested sweeps with row and matrix length fields

Every row has its own leading dimension on the table wire. Empty
matrices still carry the outer length field.
-/

namespace GI.RAM.First.Matrix

open WindowInput.Pair

variable {n : ℕ} {α : Type}

theorem vector_bits (a : Codec α) (f : Fin n → α) :
    (a.vector n).put f =
      Codec.nat.put n ++ (List.ofFn (fun i => a.put (f i))).flatten := by
  change Codec.nat.put (List.ofFn f).length ++ (List.ofFn f).flatMap a.put = _
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

def length := Program.seq (copy 25 3 5) (prependUnary 3 1)

theorem length_run (s : State) (hd : s.reg 25 = ones n)
    (h₃ : s.reg 3 = []) (h₅ : s.reg 5 = []) :
    RunsTo length s (s.set 1 (Codec.nat.put n ++ s.reg 1)) (18*n+7) := by
  have hc := copy_exec s (show 25 ≠ 3 by decide) (show 25 ≠ 5 by decide)
    (by decide) h₅
  rw [hd,h₃,List.append_nil,ones_length] at hc
  have hr := hc.seq (prependUnary_exec _ (show 3 ≠ 1 by decide) n (State.set_here ..))
  rw [State.set_set,State.set_eq _ h₃,State.set_other _ (show 1 ≠ 3 by decide)] at hr
  exact hr.within.mono (by omega)

def vectorFee (n b : ℕ) := fee n b + 18*n + 8

def write (k : ℕ) (p : Program) := Program.seq (fill k p) length

theorem write_run {k b : ℕ} {p : Program} (a : Codec α) (f : Fin n → α)
    (s : State) (hd : s.reg 25 = ones n) (h₃ : s.reg 3 = []) (h₅ : s.reg 5 = [])
    (hr : RunsTo (fill k p) s
      (s.set 1 ((List.ofFn fun i => a.put (f i)).flatten ++ s.reg 1)) (fee n b)) :
    RunsTo (write k p) s (s.set 1 ((a.vector n).put f ++ s.reg 1)) (vectorFee n b) := by
  have he := hr.seq (length_run (n := n) _ (by simp [hd]) (by simp [h₃]) (by simp [h₅]))
  rw [State.set_here,State.set_set] at he
  rw [vector_bits,List.append_assoc]
  exact he.mono (by unfold vectorFee; omega)

end GI.RAM.First.Matrix
