module

public import GIModel.Action
public import GITheory.Group.Composition

@[expose] public section

/-!
# Numbered points partitioned into transported rows

The point action can have a kernel. The row permutation is trivial
on the subgroup over the identity of the top. Surjectivity excludes
empty rows while allowing an empty display.
-/

namespace GI.Faithful.Rows

structure Display (D : Type) [Group D] (S : Subgroup D) where
  n : ℕ
  k : ℕ
  points : RightAction D (Fin n)
  rows : RightAction D (Fin k)
  owner : Fin n → Fin k
  onto : Function.Surjective owner
  equivariant : ∀ x g, owner (points.act x g) = rows.act (owner x) g
  trivial : S ≤ rows.toPerm.ker

namespace Display

variable {D : Type} [Group D] {S : Subgroup D} (z : Display D S)

abbrev Fiber (i : Fin z.k) := {x // z.owner x = i}

theorem fiber_nonempty (i : Fin z.k) : Nonempty (z.Fiber i) := by
  obtain ⟨x,hx⟩ := z.onto i
  exact ⟨⟨x,hx⟩⟩

theorem count : z.k ≤ z.n := by
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective z.owner z.onto

theorem fixes (s : S) (i : Fin z.k) : z.rows.act i s.val = i := by
  rw [← z.rows.inv_toPerm_apply,MonoidHom.mem_ker.mp (z.trivial s.property),inv_one]
  rfl

theorem pointwise (s : S) (x : Fin z.n) :
    z.owner (z.points.act x s.val) = z.owner x := by
  rw [z.equivariant,z.fixes]

structure Bounded (d P N c M : ℕ) : Prop where
  degree : z.n ≤ (P*N)^c
  width : ∀ i, Nat.card (z.Fiber i) ≤ P^c * M
  classBound : GammaHat d z.points.toPerm.range

theorem Bounded.rows {d P N c M : ℕ} (h : z.Bounded d P N c M) : z.k ≤ (P*N)^c :=
  z.count.trans h.degree

end Display
end GI.Faithful.Rows
