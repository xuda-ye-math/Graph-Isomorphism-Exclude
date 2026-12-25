module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Lift.Reply

@[expose] public section

/-!
# The ambient request packet

The ambient generator list replaces the subgroup list in the packet.
The two coset lists keep their original lengths. The fee counts both
packets, so an ambient group with a longer list is also covered.
-/

namespace GI.Vector.Homogeneous.Terminal.Lift

open GI.Faithful GI.Tables GI.Bound

variable {G H : Type} [Group G] [Group H] {k s n : ℕ}
    (R : Numbered k s G) (T : Numbered k s H) (i : G →* H) (w : Tables.Question k G)

theorem length : (rebase i w).measure T ≤ (w.measure R + T.gens.length)^13 := by
  let N := w.measure R + T.gens.length
  have hu : w.measure R ≤ N := Nat.le_add_right _ _
  have hl := w.problem.lists_le (addAuxiliary R w.extra)
  have hh : s + w.extra.degree + w.problem.q + 2 ≤ w.measure R :=
    w.problem.header (addAuxiliary R w.extra)
  have hg : R.gens.length + w.extra.gens.length ≤ w.measure R :=
    (w.base_once R).symm.le.trans (w.problem.gens_le _)
  have hn : 16 ≤ N := (w.problem.min_measure _).trans hu
  have hb : w.problem.left.generators.length + w.problem.right.generators.length ≤ N^3 :=
    (hl.trans hu).trans (Nat.le_self_pow (by decide) _)
  apply WreathRequest.size _ _ hn
  · change s + w.extra.degree + 1 ≤ N
    omega
  · change w.problem.q + 1 ≤ N
    omega
  · rw [(rebase i w).base_once T]
    change T.gens.length + w.extra.gens.length ≤ w.measure R + T.gens.length
    omega
  · simpa only [rebase,GeneratorCoset.project,List.length_map] using
      (Nat.le_add_right _ _).trans hb
  · simpa only [rebase,GeneratorCoset.project,List.length_map] using
      (Nat.le_add_left _ _).trans hb

def charge (e : ℕ) := w.measure R ^ (8+e) + (rebase i w).measure T ^ (8+e)

def input (r : Rates) (m : Monomial) := r.localPrice.bits.substitute m

def bits (r : Rates) (m : Monomial) :=
  (Monomial.mk 0 13).substitute ((input r m).plus ⟨0,12⟩)

def fee (r : Rates) (m : Monomial) :=
  let p : Monomial := ⟨0,8+r.operation⟩
  (p.substitute (input r m)).plus (p.substitute (bits r m))

variable {b : ℕ} {r : Rates} {m : Monomial} (hb : 0 < b) (hn : 2 ≤ n)
    (hg : T.gens.length ≤ n^12) (hw : w.measure R ≤ (input r m).eval b n)

include hb hn hg hw in
theorem bit_bound : (rebase i w).measure T ≤ (bits r m).eval b n := by
  rw [bits,Monomial.substitute_eval,Monomial.eval,Nat.pow_zero,Nat.one_mul]
  refine (length R T i w).trans (Nat.pow_le_pow_left ?_ _)
  apply le_trans _ (Monomial.plus_eval _ _ hb hn)
  simpa only [Monomial.eval,Nat.pow_zero,Nat.one_mul] using Nat.add_le_add hw hg

include hb hn hg hw in
theorem charge_bound : charge R T i w r.operation ≤ (fee r m).eval b n := by
  apply le_trans _ (Monomial.plus_eval _ _ hb hn)
  have ha (p : Monomial) :
      ((Monomial.mk 0 (8+r.operation)).substitute p).eval b n = p.eval b n ^ (8+r.operation) := by
    rw [Monomial.substitute_eval,Monomial.eval,Nat.pow_zero,Nat.one_mul]
  rw [ha,ha]
  exact Nat.add_le_add (Nat.pow_le_pow_left hw _)
    (Nat.pow_le_pow_left (bit_bound R T i w hb hn hg hw) _)

end GI.Vector.Homogeneous.Terminal.Lift
