module

public import Isomorphism.First.Caller.Preamble
public import Isomorphism.First.Alternative.Direct.Entry
public import Isomorphism.Rooted.Interface

@[expose] public section

/-!
# A common register frame for the rooted controller and the table caller

A fixed permutation sends the local degree register to the controller's
degree register and exposes a clean low register bank. The local table
block can retain its header in register 28 during an intersection.
The controller's private registers and all memory are preserved.
-/

namespace GI.Graph.FirstPlans.Frame

open GI.RAM GI.RAM.First Alternative.Direct

def outer (deg : ℕ) : Interface where
  slot := 0
  degree := 26
  different := by decide
  ready s := ∀ i, (1 ≤ i ∧ i ≤ 29 ∧ i ≠ 26) ∨ 30+deg ≤ i → s.reg i = []

def bank (deg : ℕ) : Bank (outer deg) where
  start := 30+deg
  slot := by change 0 < 30+deg; omega
  empty hs i hi := hs.1 i (.inr hi)

theorem compatible {deg d : ℕ} {s : State} (h : (outer deg).prepared d s) :
    (Alternative.Direct.inner (deg+1)).prepared d s :=
  ⟨⟨h.1 27 (.inl (by decide)),fun i hi => h.1 i (by omega)⟩,h.2⟩

def names (deg : ℕ) :=
  (Layout.bank (deg-29)).trans (Equiv.swap (deg+26) deg)

variable {deg d : ℕ} (hd : 40 ≤ deg)

include hd

theorem low_name {i : ℕ} (hi : 1 ≤ i) (hu : i ≤ 29) :
    names deg i = Equiv.swap (deg+26) deg (deg+i) := by
  change Equiv.swap _ _ (Layout.exchange _ _) = _
  rw [Layout.exchange,ite_eq_left ⟨hi,hu⟩,show i+(deg-29+29) = deg+i by omega]

theorem slot_name : names deg 0 = 0 := by
  change Equiv.swap (deg+26) deg (Layout.exchange (deg-29) 0) = 0
  rw [show Layout.exchange (deg-29) 0 = 0 by unfold Layout.exchange; split_ifs <;> omega,
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

theorem degree_name : names deg 26 = deg := by
  rw [low_name hd (by decide) (by decide),Equiv.swap_apply_left]

theorem private_name (i : ℕ) (hi : (1 ≤ i ∧ i ≤ 29 ∧ i ≠ 26) ∨ 30+deg ≤ i) :
    deg < names deg i := by
  rcases hi with ⟨hl,hu,hne⟩|hi
  · rw [low_name hd hl hu,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega
  · change deg < Equiv.swap (deg+26) deg (Layout.exchange (deg-29) i)
    rw [Layout.exchange,ite_eq_right (by omega),ite_eq_right (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    omega

theorem ready {s : State} (h : (Rooted.channel deg hd).prepared d s) :
    (outer deg).prepared d (s.rename (names deg).symm) := by
  refine ⟨fun i hi => h.1 _ (private_name hd i hi),?_⟩
  change s.reg (names deg 26) = _
  rw [degree_name hd]
  exact h.2

end GI.Graph.FirstPlans.Frame
