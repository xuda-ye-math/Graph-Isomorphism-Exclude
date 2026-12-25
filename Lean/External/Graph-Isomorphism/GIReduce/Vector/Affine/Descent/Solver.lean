module

public import GIReduce.Vector.Affine.Descent.Count

@[expose] public section

/-!
# Lifting a uniform per-node bound to the complete reduction

The zero module is an immediate success. For positive dimension
there are at most two nodes and one leaf per unit of initial
dimension, with no repeated enlargement of the size parameter.
-/

namespace GI.Vector.Affine.Procedures

variable {p d k s : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (D : Procedures d k)

open GI.Faithful GI.Faithful.Inflated GI.Tables

def solve (x : Job N) (h : AffineInput N k s) : x.Reply × ℕ :=
  if hn : 0 < N.dimension then
    let r := D.run x (Frame.Envelope.initial h) hn
    (r.reply,r.charge)
  else
    have ht := mt N.dimension_pos_iff.mpr hn
    let _ : Subsingleton N.V := not_nontrivial_iff_subsingleton.mp ht
    (x.constant (fun _ => Subsingleton.elim _ _),0)

def solver : AffineSolver d k where
  run := by
    intro _ _ _ _ _ _ _ x h
    exact D.solve x h

theorem priced {b : ℕ} (hb : ∀ s, D.Budget s (projectedCap d s ^ b)) :
    D.solver.Priced (7+b) := by
  intro t q _ X _ _ M y h
  change (D.solve y h).2 ≤ _
  rw [solve]
  split
  next hn =>
    let he := Frame.Envelope.initial h
    let r := D.run y he hn
    obtain ⟨hu,hl,hh,hc⟩ := D.run_within y he hn
    change r.nodes + 1 ≤ 2*M.dimension at hu
    have hd : r.leaves ≤ M.dimension := hl.trans hh
    have ht : t ≤ projectedCap d t := Nat.le_mul_of_pos_left _ (Scales.mk d).F_pos
    have hq : 3 ≤ projectedCap d t := (by decide : 3 ≤ 16).trans (h.1.trans ht)
    have hm := M.dimension_le_width.trans (he.width.trans (Nat.pow_le_pow_left ht 6))
    have hi : r.nodes + r.leaves ≤ 3 * M.dimension := by omega
    exact (hc _ (hb t)).trans (Size.mul (hi.trans (Size.mul (Size.one hq) hm)) le_rfl)
  exact Nat.zero_le _

end GI.Vector.Affine.Procedures
