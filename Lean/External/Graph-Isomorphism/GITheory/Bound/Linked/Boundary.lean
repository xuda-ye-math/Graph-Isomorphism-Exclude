module

public import GITheory.Bound.Linked.Ball

@[expose] public section

/-!
# Assigning one part to each row of the next ball

A row in the expanded ball has an incident part touching the old
ball. Assign the row to the other part. If both already touch, the
fixed left-right convention still respects the top action.
-/

namespace GI.Faithful.Linked.Parts

variable {Q I P : Type*} [Group Q] {ρ : RightAction Q I}
    [DecidableEq P] [Fintype I] (A : Parts ρ P)

def owner (s : Finset I) (j : I) :=
  if A.left j ∈ A.touch s then A.right j else A.left j

omit [Fintype I] in
theorem owner_meets (s : Finset I) (j : I) : A.meets (A.owner s j) j := by
  unfold owner
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem old_or_owner {s : Finset I} {j : I} (hj : j ∈ A.expand s) {p : P}
    (hp : A.meets p j) : p ∈ A.touch s ∨ p = A.owner s j := by
  obtain ⟨_,he⟩ := Finset.mem_filter.mp hj
  unfold owner
  split
  · rename_i h
    rcases hp with rfl | rfl
    · exact Or.inl h
    exact Or.inr rfl
  rename_i h
  rcases hp with rfl | rfl
  · exact Or.inr rfl
  exact Or.inl (he.resolve_left h)

theorem touch_move (i : I) (r : ℕ) (p : P) (q : Q) :
    A.action.act p q ∈ A.touch (A.ball (ρ.act i q) r) ↔ p ∈ A.touch (A.ball i r) := by
  rw [A.mem_touch,A.mem_touch]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨x,rfl⟩ := (ρ.actEquiv q).surjective j
    exact ⟨x,(A.ball_move _ _ _ _).mp hj,(A.meets_move _ _ _).mp h⟩
  rintro ⟨j,hj,h⟩
  exact ⟨_,(A.ball_move _ _ _ _).mpr hj,(A.meets_move _ _ _).mpr h⟩

theorem owner_move (i j : I) (r : ℕ) (q : Q) :
    A.owner (A.ball (ρ.act i q) r) (ρ.act j q) =
      A.action.act (A.owner (A.ball i r) j) q := by
  unfold owner
  simp only [A.left_eq,A.right_eq,A.touch_move]
  split <;> rfl

theorem neighbor_in {i j : I} (h : A.adjacent i j) : i ∈ A.component j := by
  rw [← A.closed j,A.mem_expand]
  exact ⟨j,A.root _ _,h⟩

theorem component_touch {i j : I} {p : P} (hp : A.meets p j) :
    p ∈ A.touch (A.component i) ↔ j ∈ A.component i := by
  rw [A.mem_touch]
  constructor
  · rintro ⟨k,hk,he⟩
    exact A.component_le hk (A.neighbor_in ⟨p,hp,he⟩)
  exact fun hj => ⟨j,hj,hp⟩

end GI.Faithful.Linked.Parts
