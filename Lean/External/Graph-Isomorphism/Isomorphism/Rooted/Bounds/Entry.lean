module

public import GIMachine.Graph.Rooted.Assignment
public import GIMachine.Graph.Rooted.Matrix.Load
public import Isomorphism.Rooted.Interface
public import Isomorphism.Rooted.Bounds.Trial

@[expose] public section

/-!
# The prepared frame of a rooted trial

Only the registers visible to the trial are bounded here. In particular
the word in register 30, owned by the outer matching procedure, has
no length restriction.
-/

namespace GI.Graph.Rooted.Pair

open GI.RAM GI.RAM.GraphControl GI.RAM.GraphControl.Rooted Search

variable {n deg : ℕ} {r t : Rows n} {saved : Bits} {a b : Fin n}
  {G H : SimpleGraph (Fin n)}

def cap (n : ℕ) := 409600*(n+2)^12 + (n+n)*(n+n) + 4*n + 32

noncomputable def input (deg : ℕ) (r t : Rows n) (saved : Bits) (a b : Fin n)
    (G H : SimpleGraph (Fin n)) : State :=
  ((entry deg r t saved a b).set 34 (matrix G)).set 35 (matrix H)

private theorem entry_unused (hd : 40 ≤ deg) {i : ℕ} (hi : i = 0 ∨ 31 ≤ i) (hne : i ≠ deg) :
    (entry deg r t saved a b).reg i = [] := by
  simp (disch := omega) [entry,anchored,profiled,withProfile,tables,loaded,State.initial]

theorem entry_34 (hd : 40 ≤ deg) : (entry deg r t saved a b).reg 34 = [] :=
  entry_unused hd (by decide) (by omega)

theorem entry_35 (hd : 40 ≤ deg) : (entry deg r t saved a b).reg 35 = [] :=
  entry_unused hd (by decide) (by omega)

theorem input_empty (hd : 40 ≤ deg) {i : ℕ} (hi : i = 0 ∨ 31 ≤ i ∧ i ≤ 33 ∨ i = 36) :
    (input deg r t saved a b G H).reg i = [] := by
  rw [input,State.set_other _ (show i ≠ 35 by omega),State.set_other _ (show i ≠ 34 by omega)]
  exact entry_unused hd (by omega) (by omega)

theorem input_degree (hd : 40 ≤ deg) :
    (input deg r t saved a b G H).reg deg = Codec.nat.put (internalDegree r t) := by
  simp (disch := omega) [input,entry,anchored,profiled,withProfile,tables,loaded]

private theorem matrix_bound (G : SimpleGraph (Fin n)) : (matrix G).length ≤ cap n := by
  apply (matrix_length G).trans
  unfold cap
  rw [show (n+n)*(n+n) = 2*n*n + 2*n*n by ring]
  omega

theorem entry_ready (hd : 40 ≤ deg) : RAM.Rooted.Ready deg (cap n) (entry deg r t saved a b) := by
  have hn : n ≤ cap n := by unfold cap; omega
  refine ⟨fun i hi => entry_unused hd (by omega) (by omega),?_⟩
  intro i hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|hi
  · rw [entry_unused hd (by decide) (by omega)]
    exact Nat.zero_le _
  · change (ones (b.val+1)).length ≤ _
    rw [ones_length]
    omega
  · change (ones n).length ≤ _
    rwa [ones_length]
  · change (ones (a.val+1)).length ≤ _
    rw [ones_length]
    omega
  · change ((Codec.nat.vector n).put (componentSize r)).length ≤ _
    apply (vector_bound _ (componentSize_bound r)).trans
    unfold vectorBound cap
    rw [show (n+n)*(n+n) = 4*(n*n) by ring,Nat.mul_add,Nat.mul_one]
    omega
  · rw [entry_unused hd (by omega) (by omega)]
    exact Nat.zero_le _

theorem input_ready (hd : 40 ≤ deg) : RAM.Rooted.Ready deg (cap n) (input deg r t saved a b G H) :=
  ((entry_ready hd).set (i := 34) (by omega) (matrix_bound G)).set
    (i := 35) (by omega) (matrix_bound H)

end GI.Graph.Rooted.Pair
