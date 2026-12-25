module

public import GITheory.Position.Batches.Mixed.Pick.Tower

@[expose] public section

/-!
# A seed of the prescribed size with a small orbit

Under a bound of 2^t on the degree and on each nonabelian simple
section, a seed of size n at most t² has at most 2^(8t²) translates.
The zero and intransitive cases are included.
-/

noncomputable section
namespace GI.Position.Batches.Mixed.Pick

open GI.Selection GI.Tables.Subset

variable {G X : Type} [Group G] {D : Slots G X} (R : LocalAction D)
  [Finite G] [Fintype X] [DecidableEq X] {t n : ℕ}

theorem choose_union (hg : SimpleBound t R.move.range) (ht : Nat.card X ≤ 2^t)
    (hn : n ≤ Fintype.card X) :
    ∃ (K : Subgroup G) (B : Finset X), K.index ≤ 2^(4*t^2) ∧
      n ≤ B.card ∧ B.card ≤ 4*n ∧ Holds (RightAction.ofPerm R.move) K B := by
  have htop : (⊤ : Subgroup G).index ≤ 2^(4*t^2) := by
    rw [Subgroup.index_top]
    exact Nat.pow_pos (by decide)
  by_cases h : n = 0
  · exact ⟨⊤,∅,htop,by simp [h],by simp,fun _ _ x hx => False.elim (Finset.notMem_empty x hx)⟩
  by_cases hs : ∀ x, (R.orbit x).card ≤ n
  · have ho (x) (_ : x ∈ (Finset.univ : Finset X)) :
        ∃ W : Finset X, x ∈ W ∧ W.card ≤ n ∧ Holds (RightAction.ofPerm R.move) ⊤ W := by
      refine ⟨R.orbit x,R.orbit_self x,hs x,?_⟩
      intro g _ y hy
      have hg : g⁻¹ ∈ R.stab (R.orbit x) := (R.orbit_root _).symm ▸ Subgroup.mem_top _
      rw [RightAction.ofPerm_act,← map_inv]
      exact (hg y).mpr hy
    obtain ⟨B,hb,hc,he⟩ := greedy Finset.univ (Nat.pos_of_ne_zero h)
      (hn.trans_eq Finset.card_univ.symm) ho
    exact ⟨⊤,B,htop,hb,by omega,he⟩
  obtain ⟨x,hx⟩ := not_forall.mp hs
  have ha : anchor R x ≤ R.stab (R.root x).val := by
    change _ ≤ R.stab (R.orbit x)
    rw [R.orbit_root]
    exact le_top
  obtain ⟨Q,A,hQ,hc,he⟩ := descend R (P := R.root x) x (R.orbit_self x) ha
    (Nat.pos_of_ne_zero h) (lt_of_not_ge hx)
  exact choose_region A hg ht (Nat.pos_of_ne_zero h) hc he hQ

theorem seed (hg : SimpleBound t R.move.range) (ht : Nat.card X ≤ 2^t)
    (hn : n ≤ Fintype.card X) :
    ∃ B : Finset X, B.card = n ∧
      volume (action (RightAction.ofPerm R.move)) ⊤ B ≤ 2^(4*t^2+4*n) := by
  obtain ⟨K,A,hi,ha,hc,h⟩ := choose_union R hg ht hn
  obtain ⟨B,hb,hv⟩ := trim h ha
  refine ⟨B,hb,hv.trans ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul hi (Nat.pow_le_pow_right (by decide) hc)

theorem local_seed (hg : SimpleBound t R.move.range) (ht : Nat.card X ≤ 2^t) :
    ∃ B : Finset X, B.card = min (Fintype.card X) (t^2) ∧
      volume (action (RightAction.ofPerm R.move)) ⊤ B ≤ 2^(8*t^2) := by
  obtain ⟨B,hb,hv⟩ := seed R hg ht (min_le_left _ (t^2))
  exact ⟨B,hb,hv.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

end GI.Position.Batches.Mixed.Pick
