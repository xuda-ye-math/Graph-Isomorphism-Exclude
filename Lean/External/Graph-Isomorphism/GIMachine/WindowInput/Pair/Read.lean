module

public import GIMachine.WindowInput.Pair.Multiply
public import GIMachine.Encoding.Access

@[expose] public section

/-!
# Optional permutation coordinates

A generator lives on only one coordinate. The shift has two active
coordinates. A missing table therefore selects the identity program
at compile time, without allocating an identity table.
-/

namespace GI.RAM.WindowInput.Pair

open Window

variable {n : ℕ}

def Stored (s : State) (p : Table n) : Option ℕ → Prop
  | none => p = 1
  | some k => 8 < k ∧ s.reg k = (Codec.permutation n).put p

def consult (i : ℕ) : Option ℕ → Program
  | none => .skip
  | some k => access k i 5 6

variable {s t : State} {k : Option ℕ} {p : Table n}

theorem Stored.stable (h : Stored s p k) (h' : preserved s t) : Stored t p k := by
  cases k with
  | none => exact h
  | some k =>
    obtain ⟨hk,hp⟩ := h
    exact ⟨hk,(h' k (by omega) (by omega)).trans hp⟩

theorem Stored.set (h : Stored s p k) {i : ℕ} (hi : i ≤ 8) (w : Bits) :
    Stored (s.set i w) p k := by
  cases k with
  | none => exact h
  | some k =>
    obtain ⟨hk,hp⟩ := h
    exact ⟨hk,(State.set_other _ (by omega) _).trans hp⟩

theorem consult_run (h : Stored s p k) (i : ℕ) (hi : i ≠ 5) (x : Fin n)
    (hx : s.reg i = ones (x.val+1)) (h₅ : s.reg 5 = []) (h₆ : s.reg 6 = []) :
    RunsTo (consult i k) s (s.set i (ones ((p x).val+1))) (accessCost n) := by
  cases k with
  | none =>
    change p = 1 at h
    rw [h, Equiv.Perm.one_apply,s.set_eq hx]
    exact (Executes.skip _).within.mono (by unfold accessCost; omega)
  | some k =>
    obtain ⟨hk,hp⟩ := h
    exact perm_access s (show k ≠ 5 by omega) (show k ≠ 6 by omega)
      (show 5 ≠ 6 by decide) hi p x hp hx h₅ h₆

def readPair (a b : Option ℕ) := Program.seq (consult 3 a) (consult 4 b)

theorem readPair_run {q : Table n} {l : Option ℕ} (hp : Stored s p k) (hq : Stored s q l)
    (i j : Fin n) (hi : s.reg 3 = ones (i.val+1)) (hj : s.reg 4 = ones (j.val+1))
    (h₅ : s.reg 5 = []) (h₆ : s.reg 6 = []) :
    RunsTo (readPair k l) s ((s.set 3 (ones ((p i).val+1))).set 4 (ones ((q j).val+1)))
      (1+accessCost n+accessCost n) :=
  (consult_run hp 3 (by decide) i hi h₅ h₆).seq
    (consult_run (hq.set (show 3 ≤ 8 by decide) _) 4 (by decide) j hj h₅ h₆)

end GI.RAM.WindowInput.Pair
