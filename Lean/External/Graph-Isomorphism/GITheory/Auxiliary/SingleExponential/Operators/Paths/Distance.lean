module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Test

@[expose] public section

/-!
# Distance at the first unequal identification

Bipartite parity lets us cancel an edge from the far side when
its prefix has maximal length. Reversing both walks and shortening
their prefixes permits either orientation of a discrepant pair.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) {i j k l : I} {g h : G}

namespace Walk

variable {N}

theorem parity (a : N.Walk i j) : N.side i = N.side j ↔ a.length % 2 = 0 := by
  induction a with
  | nil => simp [length]
  | @push j k b e ih =>
    rw [length]
    have ne := N.cross e
    have flip : N.side i = N.side k ↔ N.side i ≠ N.side j := by
      revert ne
      cases N.side i <;> cases N.side j <;> cases N.side k <;> decide
    rw [flip,Ne,ih]
    omega

theorem unequal (a : N.Walk i j) (b : N.Walk i k) (e : N.adj j k) :
    a.length ≠ b.length := by
  intro h
  have eq := a.parity.trans ((h ▸ b.parity.symm) : a.length % 2 = 0 ↔ N.side i = N.side k)
  have ne := N.cross e
  revert ne eq
  cases N.side i <;> cases N.side j <;> cases N.side k <;> decide

end Walk

namespace Guide

variable {N : Network F G I C} {n : ℕ} {i j k : I} {g h : G} (D : N.Guide)
variable (c : N.Coherent n)
include c

theorem old_arc (r : N.Reach n i j) (a : N.Arrival n i j) :
    D.arc a = (D.take r).arc := by
  obtain ⟨k,s,p⟩ := a
  rcases p with rfl|e
  · rw [arc,D.old s]
  rw [arc,D.edge s e]
  have h := (D.take s).unequal (D.take r) e
  have u := D.bound s
  have v := D.bound r
  by_cases short : (D.take s).length < n
  · exact c _ _ (by rw [Walk.length]; omega) v
  have rev := c ((D.take r).push (N.flip e)) (D.take s) (by rw [Walk.length]; omega) u
  rw [Walk.arc,N.reverse e] at rev
  rw [Walk.arc,← rev,Arc.trans_assoc,Arc.symm_trans,Arc.trans_refl]

theorem distant (h : ¬ D.Uniform n i j) : ¬ N.Reach n i j := by
  intro r
  exact h (fun a b => by rw [D.old_arc c r a,D.old_arc c r b])

theorem reversed (h : ¬ D.Uniform n i j) : ¬ D.Uniform n j i := by
  intro e
  apply h
  intro a b
  obtain ⟨p,hp⟩ := D.covers c (D.walk a).reverse
    ((D.walk a).reverse_length.trans_le (D.short a))
  obtain ⟨q,hq⟩ := D.covers c (D.walk b).reverse
    ((D.walk b).reverse_length.trans_le (D.short b))
  have he := e p q
  rw [hp,hq,Walk.reverse_arc,Walk.reverse_arc] at he
  exact congrArg AlgEquiv.symm he

end Guide

theorem Last.is_edge {N : Network F G I C} {n : ℕ} (a : N.Last n i j k)
    (h : ¬ N.Reach n i j) : N.adj k j :=
  a.2.resolve_left fun e => h (e ▸ a.1)

theorem distant_shift {N : Network F G I C} {n : ℕ} (h : ¬ N.Reach n i j) (g : G) :
    ¬ N.Reach n (N.ρ.act i g) (N.ρ.act j g) :=
  fun e => h (by simpa using e.shift g⁻¹)

end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
