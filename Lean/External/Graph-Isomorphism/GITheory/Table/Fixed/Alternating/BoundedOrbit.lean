module

public import GITheory.Table.Fixed.Alternating.Orbit

@[expose] public section

/-!
# A bounded orbit counter

Each round either produces at most the permitted number of
representatives or aborts. In particular this procedure also has a
polynomial bound for elements with an enormous conjugacy class.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Sift

variable {G X : Type} [Group G] (ρ : RightAction G X) (x : X) [DecidableEq X]
    (s : List G) (m : ℕ)

def trim (m : ℕ) (l : List G) : Option (List G) := if l.length ≤ m then some l else none

def bounded : ℕ → Option (List G)
  | 0 => trim m [1]
  | i+1 => (bounded i).bind fun l => trim m (prune ρ x (expand s l))

theorem bounded_eq (i : ℕ) : bounded ρ x s m i = trim m (stages ρ x s i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [bounded,ih]
    by_cases h : (stages ρ x s i).length ≤ m
    · rw [trim,ite_eq_left h]
      rfl
    have hl := Finset.card_le_card (reached_mono ρ x s i)
    rw [reached_card,reached_card] at hl
    rw [trim,ite_eq_right h,trim,ite_eq_right (mt (le_trans hl) h)]
    rfl

theorem bounded_some {i : ℕ} {l : List G} :
    bounded ρ x s m i = some l ↔ (stages ρ x s i).length ≤ m ∧ stages ρ x s i = l := by
  rw [bounded_eq,trim]
  split <;> simp_all

theorem expansion_bound {i : ℕ} {l : List G} (h : bounded ρ x s m i = some l) :
    (expand s l).length ≤ m * (1 + 2 * s.length) := by
  obtain ⟨hl,rfl⟩ := (bounded_some _ _ _ _).mp h
  rw [expand_length]
  exact Nat.mul_le_mul_right _ hl

theorem length_full [Fintype X] (hl : (stages ρ x s m).length ≤ m) :
    (stages ρ x s m).length = (orbitReps ρ x s).length := by
  rw [orbitReps,← reached_card,← reached_card]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨r,hr,rfl⟩ := (mem_reached _ _ _).mp hy
    exact (mem_reached _ _ _).mpr (orbitReps_complete ρ x s (stages_inside _ _ _ _ _ hr))
  intro hy
  obtain ⟨r,hr,rfl⟩ := (mem_reached _ _ _).mp hy
  by_contra hn
  rw [← reached_card] at hl
  exact hl.not_gt (strict_growth _ _ _ (stages_inside _ _ _ _ _ hr) m hn)

variable [DecidableEq G] [Finite G] (g : G) (hs : listGroup s = ⊤)

include hs in
theorem conjugates {l : List G} (h : bounded (conjugate G) g s m m = some l) :
    Nat.card G = Nat.card (Subgroup.centralizer {g}) * l.length := by
  let := Fintype.ofFinite G
  obtain ⟨hl,rfl⟩ := (bounded_some _ _ _ _).mp h
  have he := stabilizer_order (conjugate G) g s
  have hz : (conjugate G).stabilizer g = Subgroup.centralizer {g} := by
    ext a
    rw [RightAction.mem_stabilizer,Subgroup.mem_centralizer_singleton_iff,commute_iff_eq]
    change a⁻¹ * g * a = g ↔ _
    rw [mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]
  rw [hs,Subgroup.card_top,top_inf_eq,hz] at he
  rw [length_full _ _ _ m hl]
  exact he

end GI.Tables.Fixed.Recognition
