module

public import GIMachine.First.Atom.Strong.Levels
public import GIMachine.First.Atom.Probe.Orbit
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Bounded rebuild from one repair

A successful check is a fixed point. Every unsuccessful check prepends
one element. The counted permutation list therefore has a polynomial
size bound throughout the fixed-fuel loop, even when the given points
are not a base.
-/

noncomputable section

namespace GI.RAM.First.Atom.Strong

section

variable (v : View) (xs : List v.X)

def step (s : List v.G) := (Sift.repair v.D.ρ xs s).toList ++ s

def rounds (s : List v.G) (k : ℕ) := (step v xs)^[k] s

theorem rounds_eq (s : List v.G) (k : ℕ) :
    rounds v xs s k = Sift.rebuild v.D.ρ xs k s := by
  unfold rounds
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Sift.rebuild]
    cases he : Sift.repair v.D.ρ xs s with
    | none =>
      exact Function.iterate_fixed (show step v xs s = s by rw [step, he]; rfl) _
    | some g =>
      rw [Function.iterate_succ_apply, show step v xs s = g :: s by rw [step, he]; rfl]
      exact ih _

theorem rounds_length (s : List v.G) (k : ℕ) :
    (rounds v xs s k).length ≤ s.length+k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [rounds, Function.iterate_succ_apply', step, List.length_append]
    have h : ∀ z : Option v.G, z.toList.length ≤ 1 := by rintro (_|_) <;> simp
    unfold rounds at ih
    exact (Nat.add_le_add (h _) ih).trans (by omega)

theorem rounds_bound (s : List v.G) {k b : ℕ} (hk : k ≤ b) :
    ((Codec.permutation v.n).list.put ((rounds v xs s k).map v.act)).length ≤
      Probe.space v.n (s.length+b) := by
  have le : ((rounds v xs s k).map v.act).length ≤ s.length+b := by
    rw [List.length_map]
    exact (rounds_length v xs s k).trans (Nat.add_le_add_left hk _)
  exact Probe.list_size _ le

end

end GI.RAM.First.Atom.Strong
