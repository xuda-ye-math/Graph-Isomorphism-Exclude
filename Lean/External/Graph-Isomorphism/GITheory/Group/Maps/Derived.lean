module

public import GITheory.Group.Maps.Normal
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-!
# Commutator generators and a bounded solvability test

To compute the commutator of two normal subgroups, start with the
commutators of the generators and take their normal closure. After
taking the quotient by that closure, the two images centralize each
other. This gives the converse inclusion without enumerating words.
-/

namespace GI

open scoped commutatorElement

variable {G X : Type*} [Group G]

/-- A descending chain that cannot restart after equality must have
stabilized after the binary logarithmic order bound. -/
theorem subgroup_descent [Finite G] (F : ℕ → Subgroup G) {m : ℕ}
    (hcard : Nat.card G ≤ 2 ^ m) (hmono : Antitone F)
    (hfix : ∀ i, F (i+1) = F i → F (i+2) = F (i+1)) :
    ∀ k, m ≤ k → F k = F m := by
  have hstep (i : ℕ) (hi : F (i+1) = F i) (j : ℕ) (hij : i ≤ j) : F (j+1) = F j := by
    induction j, hij using Nat.le_induction with
    | base => exact hi
    | succ j _ ih => exact hfix j ih
  have hstable : F (m+1) = F m := by
    by_contra h
    have hlt (i : ℕ) (hi : i ≤ m) : F (i+1) < F i :=
      lt_of_le_of_ne (hmono (Nat.le_succ i)) (fun he => h (hstep i he m hi))
    have hpow (i : ℕ) (hi : i ≤ m+1) : 2 ^ i * Nat.card (F i) ≤ Nat.card G := by
      induction i with
      | zero => simpa using (F 0).card_le_card_group
      | succ i ih =>
        rw [pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left _ (subgroup_doubles (hlt i (by omega)))).trans (ih (by omega))
    have hbad := (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := F (m+1)))).trans
      ((hpow _ le_rfl).trans hcard)
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)).not_ge hbad
  intro k hk
  exact le_antisymm (hmono hk) (by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => rw [hstep _ hstable k hk]; exact ih)

theorem derivedSeries_stable [Finite G] {m : ℕ} (hcard : Nat.card G ≤ 2 ^ m) :
    ∀ k, m ≤ k → Subgroup.derivedSeries G k = Subgroup.derivedSeries G m := by
  apply subgroup_descent _ hcard (Subgroup.derivedSeries_antitone G)
  intro i hi
  rw [Subgroup.derivedSeries_succ G (i+1), hi, ← Subgroup.derivedSeries_succ, hi]

theorem isSolvable_iff_at_bound [Finite G] {m : ℕ} (hcard : Nat.card G ≤ 2 ^ m) :
    Group.IsSolvable G ↔ Subgroup.derivedSeries G m = ⊥ := by
  rw [Group.isSolvable_def]
  refine ⟨?_, fun h => ⟨m, h⟩⟩
  rintro ⟨n, hn⟩
  rcases le_total n m with h | h
  · exact bot_unique ((Subgroup.derivedSeries_antitone G h).trans hn.le)
  · exact (derivedSeries_stable hcard n h).symm.trans hn

namespace NormalList

def commutators (s t : List G) : List G :=
  s.flatMap fun x => t.map fun y => ⁅x, y⁆

theorem commutators_length (s t : List G) :
    (commutators s t).length = s.length * t.length := by
  simp [commutators, List.length_flatMap]

theorem commutators_generate (s t : List G) [(listGroup s).Normal] [(listGroup t).Normal] :
    Subgroup.normalClosure {z | z ∈ commutators s t} = ⁅listGroup s, listGroup t⁆ := by
  refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
  · intro z hz
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp (show z ∈ commutators s t from hz)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)
  · let N := Subgroup.normalClosure {z | z ∈ commutators s t}
    let q := QuotientGroup.mk' N
    have hmap : ⁅listGroup s, listGroup t⁆.map q = ⊥ := by
      rw [Subgroup.map_commutator, Subgroup.commutator_comm,
        Subgroup.commutator_eq_bot_iff_le_centralizer]
      unfold listGroup
      rw [MonoidHom.map_closure, MonoidHom.map_closure, Subgroup.centralizer_closure,
        Subgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
      rintro _ ⟨x, hx, rfl⟩
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff (N := N) _).mpr
        (Subgroup.subset_normalClosure
          (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩))
    exact ((Subgroup.map_eq_bot_iff _).mp hmap).trans (QuotientGroup.ker_mk' N).le

variable (ρ : RightAction G X) [Fintype X] [DecidableEq X] [DecidableEq G]
  (points : List X) (ambient : List G)

def bracket (s t : List G) := compute ρ points ambient (commutators s t)

def derived : ℕ → List G
  | 0 => compressWith (Sift.fastMember ρ points) ambient
  | n+1 =>
    let s := derived n
    bracket ρ points ambient s s

def solvable : Bool :=
  (derived ρ points ambient (Fintype.card X * Fintype.card X)).all fun g => decide (g = 1)

variable (hρ : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ points) (ha : listGroup ambient = ⊤)
include hρ hx

theorem derived_length (n : ℕ) :
    (derived ρ points ambient n).length ≤ Nat.card X * Nat.card X := by
  cases n with
  | zero => exact (Sift.fastCompress_correct ρ hρ points hx _).2
  | succ n => exact length_le ρ points ambient _ hρ hx _

theorem derived_working_length (n : ℕ) :
    (commutators (derived ρ points ambient n) (derived ρ points ambient n)).length ≤
      Nat.card X * Nat.card X * (Nat.card X * Nat.card X) := by
  rw [commutators_length]
  exact Nat.mul_le_mul (derived_length _ _ _ hρ hx _) (derived_length _ _ _ hρ hx _)

include ha

theorem bracket_correct (s t : List G) [(listGroup s).Normal] [(listGroup t).Normal] :
    listGroup (bracket ρ points ambient s t) = ⁅listGroup s, listGroup t⁆ :=
  (correct ρ points ambient _ hρ hx ha).trans (commutators_generate s t)

theorem derived_correct (n : ℕ) : listGroup (derived ρ points ambient n) = Subgroup.derivedSeries G n := by
  induction n with
  | zero => exact (Sift.fastCompress_correct ρ hρ points hx _).1.trans ha
  | succ n ih =>
    have hn : (listGroup (derived ρ points ambient n)).Normal := ih.symm ▸ Subgroup.derivedSeries_normal G n
    rw [derived, bracket_correct ρ points ambient hρ hx ha, ih, Subgroup.derivedSeries_succ]

theorem solvable_correct : solvable ρ points ambient = true ↔ Group.IsSolvable G := by
  have : Finite G := Finite.of_injective ρ.toPerm hρ
  have hb := card_le_degree_pow ρ hρ
  rw [Nat.card_eq_fintype_card (α := X)] at hb
  rw [isSolvable_iff_at_bound hb, ← derived_correct ρ points ambient hρ hx ha]
  simp [solvable, listGroup, Subgroup.closure_eq_bot_iff, Set.subset_def]

end NormalList

end GI
