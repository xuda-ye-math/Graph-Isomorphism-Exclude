module

public import GITheory.Group.Splitting.Stabilizer

@[expose] public section

/-!
# Growing a partial base along large orbits

If every short tuple leaves an orbit with more than half the letters,
the pointwise index grows by a factor of at least half the degree at
each step. All arithmetic uses natural numbers.
-/

namespace GI.Splitting

open Equiv MulAction

variable {X : Type*} [Fintype X] (H : Subgroup (Perm X))

def Balanced (s : Finset X) : Prop :=
  ∀ x : X, 2 * Nat.card (orbit (points H s) x) ≤ Fintype.card X

variable [DecidableEq X]

theorem extend (s : Finset X) (x : X) :
    Nat.card (orbit (points H s) x) * Nat.card (points H (insert x s)) ≤
      Nat.card (points H s) := by
  let L := points H (insert x s)
  have hx (g : L) : g.val • x = x :=
    (mem_fixingSubgroup_iff H).mp g.property x (Finset.mem_insert_self _ _)
  have hs (g : L) : g.val ∈ points H s :=
    (mem_fixingSubgroup_iff H).mpr fun y hy =>
      (mem_fixingSubgroup_iff H).mp g.property y (Finset.mem_insert_of_mem hy)
  let q : L → stabilizer (points H s) x := fun g => ⟨⟨g.val,hs g⟩, hx g⟩
  have hq : Function.Injective q :=
    fun _ _ he => Subtype.ext (congrArg (fun g : stabilizer (points H s) x => g.val.val) he)
  rw [orbit_formula (points H s) x]
  exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hq)

omit [DecidableEq X] in
theorem outside {s : Finset X} {x : X} (h : Fintype.card X > 1)
    (hx : Fintype.card X < 2 * Nat.card (orbit (points H s) x)) : x ∉ s := by
  intro hm
  have he : orbit (points H s) x = {x} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_orbit_self _,?_⟩
    intro y hy
    obtain ⟨g,rfl⟩ := mem_orbit_iff.mp hy
    exact (mem_fixingSubgroup_iff H).mp g.property x hm
  rw [he,Nat.card_unique] at hx
  omega

omit [DecidableEq X] in
theorem chain (hX : 1 < Fintype.card X) (m : ℕ)
    (h : ∀ s : Finset X, s.card < m → ¬ Balanced H s) :
    ∃ s : Finset X, s.card = m ∧
      (Fintype.card X)^m * Nat.card (points H s) ≤ 2^m * Nat.card H := by
  classical
  induction m with
  | zero =>
    refine ⟨∅,Finset.card_empty,?_⟩
    simpa only [pow_zero,one_mul] using Subgroup.card_le_card_group (points H ∅)
  | succ m ih =>
    obtain ⟨s,hs,hc⟩ := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    obtain ⟨x,hx⟩ := not_forall.mp (h s (by omega))
    have hl := Nat.lt_of_not_ge hx
    have hnew := extend H s x
    have hh : Fintype.card X * Nat.card (points H (insert x s)) ≤
        2 * Nat.card (points H s) := (Nat.mul_le_mul_right _ hl.le).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hnew)
    refine ⟨insert x s,by rw [Finset.card_insert_of_notMem (outside H hX hl),hs],?_⟩
    rw [pow_succ, mul_assoc, pow_succ' 2, mul_assoc 2]
    exact (Nat.mul_le_mul_left _ hh).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left 2 hc)

end GI.Splitting
