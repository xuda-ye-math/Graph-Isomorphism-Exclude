module

public import GIReduce.Table.Fibers.Solve
public import GITheory.Table.BoundedSchreier
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Bounding the orbit of a color class

A Boolean label reached by the group has exactly the same number of
true entries as the original fiber. The binomial coefficient occurs only
in the analysis. The bounded search never constructs the powerset.
-/

namespace GI.Tables.Fibers

open GI.Faithful

variable {I : Type} [Fintype I]

def support (a : I → Bool) : Finset I := Finset.univ.filter fun i => a i

theorem support_injective : Function.Injective (support (I := I)) := by
  intro a b h
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa only [support, Finset.mem_filter, Finset.mem_univ, true_and] using
    (show i ∈ support a ↔ i ∈ support b from h ▸ Iff.rfl)

variable {G : Type} [Group G] {d s n : ℕ} (R : Numbered d s G)
    (ρ : RightAction G (Fin n)) (c : Fin n → ℕ) (i : Fin n)

def count := (support (fiber R ρ c i)).card

theorem count_le : count R ρ c i ≤ (points R ρ i).card := by
  apply le_trans (Finset.card_le_univ _)
  exact (Fintype.card_coe _).le

theorem count_le_frequency :
    count R ρ c i ≤ (Finset.univ.filter fun j => c i = c j).card := by
  apply Finset.card_le_card_of_injOn (fun j => j.val) _ Subtype.val_injective.injOn
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true ((Finset.mem_filter.mp hj).2)⟩

theorem support_card (g : G) :
    (support ((action R ρ i).act (fiber R ρ c i) g)).card = count R ρ c i := by
  let σ := restricted R ρ i
  apply Finset.card_bij (fun j _ => σ.act j g⁻¹)
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j _ k _ he
    exact (σ.actEquiv g⁻¹).injective he
  · intro j hj
    refine ⟨σ.act j g, ?_, σ.act_inv j g⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change fiber R ρ c i (σ.act (σ.act j g) g⁻¹) = true
    rw [σ.act_inv]
    exact (Finset.mem_filter.mp hj).2

def binomial := (points R ρ i).card.choose (count R ρ c i)

theorem search_bound (l : List G) (m : ℕ) :
    (Sift.stages (action R ρ i) (fiber R ρ c i) l m).length ≤ binomial R ρ c i := by
  rw [← Sift.reached_card]
  let B := (Finset.univ : Finset (Orbit R ρ i)).powersetCard (count R ρ c i)
  have hb : B.card = binomial R ρ c i := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe]
    rfl
  rw [← hb]
  apply Finset.card_le_card_of_injOn support _ support_injective.injOn
  intro a ha
  obtain ⟨g, _, rfl⟩ := (Sift.mem_reached _ _ _).mp ha
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, support_card R ρ c i g⟩

theorem fixed_bound {k N : ℕ} (hN : n ≤ N) (hn : 0 < N)
    (h : count R ρ c i ≤ k ∨ (points R ρ i).card - count R ρ c i ≤ k) :
    binomial R ρ c i ≤ N ^ k := by
  have hm := le_trans (points_le R ρ i) hN
  have he {j : ℕ} (hj : j ≤ k) : (points R ρ i).card.choose j ≤ N ^ k :=
    le_trans (Nat.choose_le_pow _ _) (le_trans (Nat.pow_le_pow_left hm _) (Nat.pow_le_pow_right hn hj))
  rcases h with h | h
  · exact he h
  · rw [binomial, ← Nat.choose_symm (count_le R ρ c i)]
    exact he h

end GI.Tables.Fibers
