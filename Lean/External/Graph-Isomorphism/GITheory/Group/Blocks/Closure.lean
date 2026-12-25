module

public import GITheory.Group.Blocks
public import GITheory.Group.Sift.Orbit

@[expose] public section

/-!
# Computing invariant equivalence closure

Represent a relation by a finite set of ordered pairs. A simultaneous
pass adds reflexive, symmetric and transitive consequences and checks
images under the listed letters. Every strict pass adds at least one pair,
so the square of the domain size is a sufficient iteration bound.
-/

namespace GI.Blocks

section Iteration

variable {A : Type*} [Fintype A] (step : Finset A → Finset A)
  (grows : ∀ R, R ⊆ step R) (R : Finset A)

def rounds {A : Type*} (step : Finset A → Finset A) (R : Finset A) : ℕ → Finset A
  | 0 => R
  | n+1 => step (rounds step R n)

include grows in
omit [Fintype A] in
theorem rounds_contains (n : ℕ) : R ⊆ rounds step R n := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact Finset.Subset.trans ih (grows _)

include grows in
theorem rounds_fixed : step (rounds step R (Fintype.card A)) = rounds step R (Fintype.card A) := by
  have inc (n : ℕ) (hne : step (rounds step R n) ≠ rounds step R n) :
      n < (step (rounds step R n)).card := by
    induction n with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _)
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows _, Ne.symm hne⟩))
    | succ n ih =>
      have hprev : step (rounds step R n) ≠ rounds step R n :=
        fun he => hne (congrArg step he)
      exact lt_of_le_of_lt (ih hprev)
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows _, Ne.symm hne⟩))
  exact by_contra fun h => (Finset.card_le_univ _).not_gt (inc _ h)

end Iteration

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
  (ρ : RightAction G X) (points : List X) (s : List G)
  {R : Finset (X × X)} {r : Setoid X}

/-- A single parallel pass. Inverse letters implement the forward image
condition by inspecting preimages of the candidate pair. -/
def pass (R : Finset (X × X)) : Finset (X × X) :=
  Finset.univ.filter fun p =>
    p ∈ R ∨ p.1 = p.2 ∨ (p.2, p.1) ∈ R ∨
    (∃ z ∈ points, (p.1, z) ∈ R ∧ (z, p.2) ∈ R) ∨
    (∃ a ∈ Sift.letters s, (ρ.act p.1 a, ρ.act p.2 a) ∈ R)

theorem mem_pass (p : X × X) :
    p ∈ pass ρ points s R ↔
      p ∈ R ∨ p.1 = p.2 ∨ (p.2, p.1) ∈ R ∨
      (∃ z ∈ points, (p.1, z) ∈ R ∧ (z, p.2) ∈ R) ∨
      (∃ a ∈ Sift.letters s, (ρ.act p.1 a, ρ.act p.2 a) ∈ R) := by
  rw [pass, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

theorem pass_grows (R : Finset (X × X)) : R ⊆ pass ρ points s R :=
  fun _ h => (mem_pass _ _ _ _).mpr (Or.inl h)

def close (R : Finset (X × X)) : Finset (X × X) :=
  rounds (pass ρ points s) R (Fintype.card (X × X))

theorem close_contains (R : Finset (X × X)) : R ⊆ close ρ points s R :=
  rounds_contains _ (pass_grows ρ points s) R _

theorem close_fixed (R : Finset (X × X)) :
    pass ρ points s (close ρ points s R) = close ρ points s R :=
  rounds_fixed _ (pass_grows ρ points s) R

/-- An explicit pair set lies in this mathematical equivalence relation. -/
def Refines {X : Type*} (R : Finset (X × X)) (r : Setoid X) : Prop :=
  ∀ ⦃p⦄, p ∈ R → r p.1 p.2

/-- No pass joins a pair outside an invariant equivalence relation
containing the initial pairs. -/
theorem pass_refines (hr : ρ.Invariant r) (hR : Refines R r) :
    Refines (pass ρ points s R) r := by
  intro p hp
  rcases (mem_pass _ _ _ _).mp hp with h | h | h | ⟨z, _, hz, hz'⟩ | ⟨a, _, ha⟩
  · exact hR h
  · exact h ▸ r.refl _
  · exact r.symm (hR h)
  · exact r.trans (@hR (p.1, z) hz) (@hR (z, p.2) hz')
  · have he := hr (hR ha) a⁻¹
    simpa using he

theorem close_refines (hr : ρ.Invariant r) (hR : Refines R r) :
    Refines (close ρ points s R) r := by
  suffices ∀ n, Refines (rounds (pass ρ points s) R n) r from this _
  intro n
  induction n with
  | zero => exact hR
  | succ _ ih => exact pass_refines ρ points s hr ih

/-- The explicit relation obtained at a fixed point is an equivalence. -/
def asSetoid (hpts : ∀ x, x ∈ points) (hfix : pass ρ points s R = R) : Setoid X where
  r x y := (x, y) ∈ R
  iseqv := by
    have accept (p : X × X) (h : p ∈ pass ρ points s R) : p ∈ R := hfix ▸ h
    refine ⟨fun x => accept (x, x) ?_, fun {x y} h => accept (y, x) ?_,
      fun {x y z} h k => accept (x, z) ?_⟩
    · exact (mem_pass _ _ _ _).mpr (.inr (.inl rfl))
    · exact (mem_pass _ _ _ _).mpr (.inr (.inr (.inl h)))
    · exact (mem_pass _ _ _ _).mpr (.inr (.inr (.inr (.inl ⟨y, hpts y, h, k⟩))))

omit [Fintype X] [DecidableEq X] in
theorem inverse_letter {a : G} (ha : a ∈ Sift.letters s) : a⁻¹ ∈ Sift.letters s := by
  rcases List.mem_append.mp ha with h | h
  · exact List.mem_append_right _ (List.mem_map_of_mem h)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    rw [inv_inv]
    exact List.mem_append_left _ hb

theorem asSetoid_invariant (hpts : ∀ x, x ∈ points) (hgen : listGroup s = ⊤)
    (hfix : pass ρ points s R = R) : ρ.Invariant (asSetoid ρ points s hpts hfix) := by
  intro x y hxy g
  change (ρ.act x g, ρ.act y g) ∈ R
  apply Sift.word_induction (show g ∈ listGroup s from hgen.symm ▸ Subgroup.mem_top _)
  · rw [ρ.act_one, ρ.act_one]
    exact hxy
  · intro u _ a ha hu
    rw [ρ.act_mul, ρ.act_mul, ← hfix]
    apply (mem_pass _ _ _ _).mpr
    refine .inr (.inr (.inr (.inr ⟨a⁻¹, inverse_letter s ha, ?_⟩)))
    simpa using hu

end GI.Blocks
