module

public import GIMachine.First.Request.Prepare
public import GIMachine.WindowInput.Rename

@[expose] public section

/-!
# Relocating a table computation above an occupied register bank

An involution exchanges the twenty-nine low scratch registers with
an unused block starting at k+30. A final transposition sends the
input and output port to the required slot. Registers starting at
k+60 are fixed, so the high scratch premise is unchanged.
-/

namespace GI.RAM.First

namespace Layout

def exchange (k i : ℕ) :=
  if 1 ≤ i ∧ i ≤ 29 then i+(k+29)
  else if 30+k ≤ i ∧ i ≤ 58+k then i-(k+29)
  else i

theorem twice (k : ℕ) : Function.Involutive (exchange k) := by
  intro i
  unfold exchange
  split_ifs <;> omega

def bank (k : ℕ) : Equiv.Perm ℕ := ⟨exchange k,exchange k,twice k,twice k⟩

def names (slot k : ℕ) := (bank k).trans (Equiv.swap 0 slot)

theorem zero (slot k : ℕ) : names slot k 0 = slot := by
  have h : exchange k 0 = 0 := by unfold exchange; split_ifs <;> omega
  change Equiv.swap 0 slot (exchange k 0) = slot
  rw [h,Equiv.swap_apply_left]

theorem small {slot k i : ℕ} (hs : slot < k) (hl : 1 ≤ i) (hu : i ≤ 29) :
    names slot k i = i+(k+29) := by
  change Equiv.swap 0 slot (exchange k i) = _
  rw [exchange,ite_eq_left ⟨hl,hu⟩,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem large {slot k i : ℕ} (hs : slot < k) (hi : 30+(k+30) ≤ i) :
    names slot k i = i := by
  change Equiv.swap 0 slot (exchange k i) = _
  rw [exchange,ite_eq_right (by omega),ite_eq_right (by omega),
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem push (ρ : Equiv.Perm ℕ) (s : State) (w : Bits) :
    ((s.rename ρ.symm).set 0 w).rename ρ = s.set (ρ 0) w := by
  rw [State.rename_set]
  exact congrArg (fun t => State.set t (ρ 0) w) (State.rename_symm ρ.symm s)

theorem banks (slot k : ℕ) (s : State) (he : ∀ i, k ≤ i → s.reg i = []) (hs : slot < k) :
    let t := (s.set slot []).rename (names slot k).symm
    low t ∧ high (k+30) t := by
  constructor
  · intro i hi
    change (s.set slot []).reg (names slot k i) = []
    by_cases h : i = 0
    · rw [h,zero,State.set_here]
    rw [small hs (by omega) hi,State.set_other _ (by omega : i+(k+29) ≠ slot)]
    exact he _ (by omega)
  · intro i hi
    change (s.set slot []).reg (names slot k i) = []
    rw [large hs hi,State.set_other _ (by omega : i ≠ slot)]
    exact he _ (by omega)

end Layout

def relocate (slot k : ℕ) (P : Program) := P.rename (Layout.names slot k)

theorem relocate_run (slot k : ℕ) (P : Program) (u v : Bits) (b : ℕ)
    (run : ∀ s, low s → high (k+30) s → RunsTo P (s.set 0 u) (s.set 0 v) b)
    (s : State) (h : s.reg slot = u) (he : ∀ i, k ≤ i → s.reg i = []) (hs : slot < k) :
    RunsTo (relocate slot k P) s (s.set slot v) b := by
  obtain ⟨hl,hh⟩ := Layout.banks slot k s he hs
  have hr := (run _ hl hh).rename (Layout.names slot k)
  rw [Layout.push,Layout.push,Layout.zero,State.set_set,State.set_set,State.set_eq _ h] at hr
  exact hr

end GI.RAM.First
