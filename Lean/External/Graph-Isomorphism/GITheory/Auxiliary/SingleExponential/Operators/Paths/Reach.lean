module

public import GITheory.Auxiliary.SingleExponential.Operators.Paths.Network
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Bounded walks determine the comparison

A ball grows strictly until it contains its entire connected
component. One consistently transported value at each vertex
then gives a simultaneous choice of corrections on all edges.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Paths

namespace Network

variable {F G I : Type} [Field F] [Group G] {C : I → Type}
    [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (N : Network F G I C) {i j k l : I} {g h : G}

def Reach (n : ℕ) (i j : I) : Prop := ∃ a : N.Walk i j, a.length ≤ n

def Coherent (n : ℕ) : Prop :=
  ∀ ⦃i j : I⦄ (a b : N.Walk i j), a.length ≤ n → b.length ≤ n → a.arc = b.arc

variable {N} {m n : ℕ}

theorem Reach.mono (a : N.Reach m i j) (le : m ≤ n) : N.Reach n i j :=
  let ⟨p,h⟩ := a
  ⟨p,h.trans le⟩

theorem self (N : Network F G I C) (n : ℕ) (i : I) : N.Reach n i i :=
  ⟨.nil i,by simp [Walk.length]⟩

theorem Reach.push (a : N.Reach n i j) (e : N.adj j k) : N.Reach (n+1) i k :=
  let ⟨p,h⟩ := a
  ⟨p.push e,by rw [Walk.length]; exact Nat.succ_le_succ h⟩

theorem Reach.reverse (a : N.Reach n i j) : N.Reach n j i :=
  let ⟨p,h⟩ := a
  ⟨p.reverse,by rw [Walk.reverse_length]; exact h⟩

theorem Reach.shift (a : N.Reach n i j) (g : G) :
    N.Reach n (N.ρ.act i g) (N.ρ.act j g) :=
  let ⟨p,h⟩ := a
  ⟨p.shift g,by rw [Walk.shift_length]; exact h⟩

theorem reach_zero (N : Network F G I C) : N.Reach 0 i j ↔ i = j := by
  constructor
  · rintro ⟨a,h⟩
    cases a with
    | nil => rfl
    | push => simp [Walk.length] at h
  rintro rfl
  exact N.self _ _

theorem coherent_zero (N : Network F G I C) : N.Coherent 0 := by
  intro i j a b ha hb
  cases a with
  | push => simp [Walk.length] at ha
  | nil => cases b <;> simp_all [Walk.length]

private theorem grows (p : N.Walk i j) (h : ¬N.Reach n i j) :
    ∃ k, N.Reach (n+1) i k ∧ ¬N.Reach n i k := by
  induction p with
  | nil => exact (h (N.self _ _)).elim
  | @push j k _ e ih =>
    by_cases v : N.Reach n i j
    · exact ⟨k,v.push e,h⟩
    exact ih v

variable [Fintype I]

theorem short (p : N.Walk i j) : N.Reach (Fintype.card I - 1) i j := by
  classical
  let ball (n : ℕ) := Finset.univ.filter (N.Reach n i)
  have mem (n : ℕ) (j : I) : j ∈ ball n ↔ N.Reach n i j := by simp [ball]
  have large (n : ℕ) (h : ¬N.Reach n i j) : n+1 ≤ (ball n).card := by
    induction n with
    | zero => exact Finset.card_pos.mpr ⟨i,(mem _ _).mpr (N.self _ _)⟩
    | succ n ih =>
      have hn : ¬N.Reach n i j := fun e => h (e.mono (Nat.le_succ n))
      obtain ⟨k,hk,m⟩ := grows p hn
      apply (ih hn).trans_lt
      exact Finset.card_lt_card ⟨fun v hv =>
        (mem _ _).mpr (((mem _ _).mp hv).mono (Nat.le_succ n)),
        fun e => m ((mem _ _).mp (e ((mem _ _).mpr hk)))⟩
  by_contra h
  have hlt : (ball (Fintype.card I - 1)).card < Finset.univ.card :=
    Finset.card_lt_card ⟨Finset.subset_univ _,fun e => h ((mem _ _).mp (e (Finset.mem_univ j)))⟩
  rw [Finset.card_univ] at hlt
  have := large _ h
  omega

private theorem connected (N : Network F G I C) :
    Equivalence (N.Reach (Fintype.card I - 1)) := by
  refine ⟨N.self _,fun a => a.reverse,?_⟩
  rintro i j k h ⟨a,ha⟩
  clear ha
  induction a with
  | nil => exact h
  | push _ e ih =>
    obtain ⟨p,_⟩ := ih
    exact short (p.push e)

theorem complete (h : N.Coherent (Fintype.card I)) (t : Bool) :
    N.solutions t = Set.univ := by
  classical
  let E : Setoid I := ⟨_,N.connected⟩
  let root (i : I) := (Quotient.mk E i).out
  have r (i : I) : N.Reach (Fintype.card I - 1) (root i) i :=
    show E.r (root i) i from Quotient.exact (Quotient.out_eq (Quotient.mk E i))
  choose a ha using r
  apply Set.eq_univ_of_forall
  intro g
  refine ⟨fun i => (a i).arc.out t g 1,?_⟩
  intro i j e
  have hr : root i = root j := congrArg Quotient.out
    (Quotient.sound (show E.r i j from short ((Walk.nil i).push e)))
  suffices ∀ k l, k = l → ∀ (p : N.Walk k i) (q : N.Walk l j), p.length ≤ Fintype.card I - 1 →
      q.length ≤ Fintype.card I - 1 → (N.arc e).out t g (p.arc.out t g 1) = q.arc.out t g 1 by
    exact this _ _ hr (a i) (a j) (ha i) (ha j)
  rintro k l rfl p q hp hq
  have pos := Fintype.card_pos_iff.mpr (Nonempty.intro i)
  rw [← Arc.trans_out,← Walk.arc, h (p.push e) q (by rw [Walk.length]; omega) (by omega)]

end Network
end GI.Auxiliary.SingleExponential.Operators.Paths
