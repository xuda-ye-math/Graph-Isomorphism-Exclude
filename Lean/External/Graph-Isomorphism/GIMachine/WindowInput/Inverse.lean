module

public import GIMachine.WindowInput.Rows
public import GIMachine.Perm.InverseSearch

@[expose] public section

/-!
# Computing all inverse images inside a packet

The original preimage search reads register zero. Renaming that register
to thirteen leaves the unconsumed input and the output suffix intact.
-/

namespace GI.RAM.WindowInput

open Window

def searchNames := Equiv.swap (0 : ℕ) 13

def lookupInverse := Inverse.point.rename searchNames.symm

def emptySearch (s : State) :=
  s.reg 8 = [] ∧ s.reg 9 = [] ∧ s.reg 10 = [] ∧ s.reg 11 = []

variable {n : ℕ} (p : Table n)

theorem lookupInverse_spec (s : State) (h₁₃ : s.reg 13 = (Codec.permutation n).put p)
    (h₇ : s.reg 7 = ones n) (hd : emptyDigits s) (hs : emptySearch s) :
    ComputesEntry s lookupInverse p⁻¹ (Inverse.pointCost n) := by
  intro u hu h₄ y hy
  have hv : Inverse.Ready (u.rename searchNames) p y :=
    ⟨(hu 13 (by decide)).trans h₁₃, hy, h₄,
      (hu 5 (by decide)).trans hd.2.2.1, (hu 6 (by decide)).trans hd.2.2.2,
      (hu 9 (by decide)).trans hs.2.1, (hu 10 (by decide)).trans hs.2.2.1,
      (hu 11 (by decide)).trans hs.2.2.2⟩
  have he := (Inverse.point_exec hv ((hu 7 (by decide)).trans h₇)
    ((hu 8 (by decide)).trans hs.1)).rename searchNames.symm
  rw [State.rename_set,State.rename_symm] at he
  exact he

def inverseEntries := Program.seq (copy 7 2 4) (writeEntries lookupInverse)

theorem inverseEntries_run (s : State) (h₁₃ : s.reg 13 = (Codec.permutation n).put p)
    (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = []) (hd : emptyDigits s) (hs : emptySearch s) :
    RunsTo inverseEntries s (s.set 1 (entries (p⁻¹ : Table n) ++ s.reg 1)) (120*(n+1)^4) := by
  have hc := copy_exec s (show 7 ≠ 2 by decide) (show 7 ≠ 4 by decide) (by decide) hd.2.1
  rw [h₇,h₂,List.append_nil,ones_length] at hc
  have spec := lookupInverse_spec p (s.set 2 (ones n)) h₁₃ h₇ hd hs
  obtain ⟨k,hk,hb⟩ := writeEntries_exec spec _ (.refl _) n le_rfl (State.set_here ..)
    hd.1 hd.2.1
  rw [State.set_set, State.set_eq _ h₂, State.set_other _ (show 1 ≠ 2 by decide),
    firstEntries_self] at hk
  refine (hc.seq hk).within.mono ?_
  unfold Inverse.pointCost Inverse.stepCost accessCost at hb
  ring_nf at hb ⊢
  omega

def writeInverse := Program.seq inverseEntries (prependUnary 7 1)

theorem writeInverse_run (s : State) (h₁₃ : s.reg 13 = (Codec.permutation n).put p)
    (h₇ : s.reg 7 = ones n) (h₂ : s.reg 2 = []) (hd : emptyDigits s) (hs : emptySearch s) :
    RunsTo writeInverse s ((s.set 7 []).set 1 ((Codec.permutation n).put p⁻¹ ++ s.reg 1))
      (130*(n+1)^4) := by
  have he := (inverseEntries_run p s h₁₃ h₇ h₂ hd hs).seq
    (prependUnary_exec _ (show 7 ≠ 1 by decide) n (by simp [h₇])).within
  rw [State.set_here,State.swap_set _ (show 1 ≠ 7 by decide),State.set_set] at he
  rw [permutation_put,List.append_assoc]
  refine he.mono ?_
  ring_nf
  omega

end GI.RAM.WindowInput
