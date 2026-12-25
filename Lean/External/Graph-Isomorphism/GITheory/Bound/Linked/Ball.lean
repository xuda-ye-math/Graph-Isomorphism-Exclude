module

public import GITheory.Bound.Linked.Parts

@[expose] public section

/-!
# The rooted search and its components

After at most the row count many expansions every ball is closed.
Use this concrete bound even for the final equality test. Connected
rows give equal closed balls, defining a top-invariant partition.
-/

namespace GI.Faithful.Linked.Parts

variable {Q I P : Type*} [Group Q] {ρ : RightAction Q I}
    [DecidableEq P] [Fintype I] (A : Parts ρ P)

def ball (i : I) : ℕ → Finset I
  | 0 => {i}
  | r+1 => A.expand (ball i r)

theorem root (i : I) (r : ℕ) : i ∈ A.ball i r := by
  induction r with
  | zero => exact Finset.mem_singleton_self _
  | succ r ih => exact A.grows _ ih

theorem ball_succ (i j : I) (r : ℕ) :
    j ∈ A.ball i (r+1) ↔ ∃ k ∈ A.ball i r, A.adjacent j k := A.mem_expand _ _

theorem ball_move (i j : I) (r : ℕ) (q : Q) :
    ρ.act j q ∈ A.ball (ρ.act i q) r ↔ j ∈ A.ball i r := by
  induction r generalizing j with
  | zero =>
    rw [ball,ball,Finset.mem_singleton,Finset.mem_singleton]
    exact (ρ.actEquiv q).injective.eq_iff
  | succ r ih =>
    rw [A.ball_succ,A.ball_succ]
    constructor
    · rintro ⟨k,hk,he⟩
      obtain ⟨u,rfl⟩ := (ρ.actEquiv q).surjective k
      exact ⟨u,(ih u).mp hk,(A.adjacent_move _ _ _).mp he⟩
    rintro ⟨k,hk,he⟩
    exact ⟨_,(ih k).mpr hk,(A.adjacent_move _ _ _).mpr he⟩

theorem closed_or_large (i : I) (r : ℕ) :
    A.ball i (r+1) = A.ball i r ∨ r+1 ≤ (A.ball i r).card := by
  induction r with
  | zero => exact Or.inr (by simp [ball])
  | succ r ih =>
    rcases ih with he | hl
    · exact Or.inl (congrArg A.expand he)
    by_cases h : A.ball i (r+1) = A.ball i r
    · exact Or.inl (congrArg A.expand h)
    have hs : A.ball i r ⊂ A.ball i (r+1) :=
      ⟨A.grows _,fun hu => h (Finset.Subset.antisymm hu (A.grows _))⟩
    exact Or.inr (lt_of_le_of_lt hl (Finset.card_lt_card hs))

def component (i : I) := A.ball i (Fintype.card I)

theorem closed (i : I) : A.expand (A.component i) = A.component i :=
  (A.closed_or_large i _).resolve_right
    (fun h => (Nat.not_succ_le_self _) (h.trans (Finset.card_le_univ _)))

theorem shift {i j : I} (h : A.adjacent i j) (r : ℕ) :
    A.ball i r ⊆ A.ball j (r+1) := by
  induction r with
  | zero =>
    intro k hk
    obtain rfl := Finset.mem_singleton.mp hk
    exact (A.ball_succ _ _ _).mpr ⟨j,A.root _ _,h⟩
  | succ r ih => exact A.expand_mono ih

theorem ball_symm {i j : I} {r : ℕ} (h : j ∈ A.ball i r) : i ∈ A.ball j r := by
  induction r generalizing j with
  | zero => exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp h).symm
  | succ r ih =>
    obtain ⟨k,hk,hjk⟩ := (A.ball_succ _ _ _).mp h
    exact A.shift (A.symm hjk) r (ih hk)

theorem component_le {i j : I} (h : j ∈ A.component i) : A.component j ⊆ A.component i := by
  suffices h' : ∀ r, A.ball j r ⊆ A.component i from h' _
  intro r
  induction r with
  | zero =>
    intro k hk
    exact (Finset.mem_singleton.mp hk).symm ▸ h
  | succ r ih =>
    exact (A.expand_mono ih).trans (A.closed i).le

theorem connected (i j : I) : A.component i = A.component j ↔ j ∈ A.component i :=
  ⟨fun he => he.symm ▸ (show j ∈ A.component j from A.root _ _),
   fun h => Finset.Subset.antisymm (A.component_le (A.ball_symm h)) (A.component_le h)⟩

theorem connected_move (i j : I) (q : Q) :
    A.component (ρ.act i q) = A.component (ρ.act j q) ↔ A.component i = A.component j := by
  rw [A.connected,A.connected]
  exact A.ball_move _ _ _ _

end GI.Faithful.Linked.Parts
