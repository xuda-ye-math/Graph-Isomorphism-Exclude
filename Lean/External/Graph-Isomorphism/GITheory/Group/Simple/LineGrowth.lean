module

public import GITheory.Group.Simple.Lines

@[expose] public section

/-!
# Growing a set by adjoining all lines through a new point

The lines joining a point outside a closed set to the old points are
disjoint off their common point. This counts the new fixed letters.
Only the final lift in a bounded chain needs a separate argument.
-/

namespace GI.RightAction

variable {G X T : Type*} [Group G] [Group T] [Fintype X] [DecidableEq X]
    (ρ : RightAction G X) (p : G →* T)

def LineClosed (s : Finset X) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ρ.line p a b ⊆ s

namespace Covers

variable {ρ p} [Finite G] [IsSimpleGroup T] [Group.IsPerfect T] {k : ℕ}
    (h : ρ.Covers p (k+1)) {s t : Finset X} {x : X}

include h

theorem grow (hd : ρ.Double) (hk : 3 ≤ k) {m : ℕ}
    (hw : ∀ a b : X, a ≠ b → m+1 ≤ (ρ.line p a b).card)
    (hs : ρ.LineClosed p s) (hx : x ∉ s) (ht : x ∈ t)
    (hjoin : ∀ a ∈ s, ρ.line p x a ⊆ t) : s.card * m + 1 ≤ t.card := by
  let F := fun a => (ρ.line p x a).erase x
  have hxa (a) (ha : a ∈ s) : x ≠ a := fun he => hx (he.symm ▸ ha)
  have hdis : (s : Set X).PairwiseDisjoint F := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro y hya hyb
    obtain ⟨hy,hay⟩ := Finset.mem_erase.mp hya
    have hby := (Finset.mem_erase.mp hyb).2
    have he : ρ.line p x a = ρ.line p x b :=
      (h.exchange hd hk (hxa a ha) hy.symm hay).symm.trans
        (h.exchange hd hk (hxa b hb) hy.symm hby)
    have hba : b ∈ ρ.line p a x := by
      rw [line_swap,he]
      exact (h.endpoints (by omega) (hxa b hb)).2
    have hx' : x ∈ ρ.line p a b := by
      rw [h.exchange hd hk (hxa a ha).symm hab hba]
      exact (h.endpoints (by omega) (hxa a ha).symm).2
    exact hx (hs a ha b hb hab hx')
  have hle : s.biUnion F ⊆ t.erase x :=
    Finset.biUnion_subset_iff_forall_subset.mpr fun a ha => Finset.erase_subset_erase _ (hjoin a ha)
  have hsize (a) (ha : a ∈ s) : m ≤ (F a).card := by
    rw [show F a = _ from rfl, Finset.card_erase_of_mem (h.endpoints (by omega) (hxa a ha)).1]
    have ht' := hw x a (hxa a ha)
    omega
  have hsum := Finset.card_nsmul_le_sum s (fun a => (F a).card) m hsize
  rw [smul_eq_mul,← Finset.card_biUnion hdis] at hsum
  exact (Nat.add_le_add_right (hsum.trans (Finset.card_le_card hle)) 1).trans
    (Finset.card_erase_add_one ht).le

theorem selected_line (hs : s.card + 2 ≤ k) : ρ.LineClosed p (ρ.selected p s) := by
  intro a ha b hb _
  let t := insert a (insert b s)
  have ht : t.card ≤ k := by
    have h1 := Finset.card_insert_le b s
    have h2 := Finset.card_insert_le a (insert b s)
    unfold t; omega
  have hst : s ⊆ t := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have he := h.fixed_extend (by omega : s.card ≤ k+1) hst (by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (ρ.mem_selected p).mp ha
    rcases Finset.mem_insert.mp hy' with rfl | hy''
    · exact (ρ.mem_selected p).mp hb
    · exact h.fixed_self (by omega) hy'')
  have hle := h.lift_anti (s := {a,b}) (by unfold t; simp [Finset.insert_subset_iff]) ht
  rw [he] at hle
  intro y hy
  exact (ρ.mem_selected p).mpr (hle.trans ((ρ.mem_selected p).mp hy))

theorem selected_join (hs : s.card + 2 ≤ k) (x a : X) (ha : a ∈ ρ.selected p s) :
    ρ.line p x a ⊆ ρ.selected p (insert x s) := by
  have h1 := Finset.card_insert_le x s
  have h2 := Finset.card_insert_le a (insert x s)
  have ht : (insert a (insert x s)).card ≤ k := by omega
  have he := h.fixed_extend (by omega : (insert x s).card ≤ k+1) (Finset.subset_insert a _)
    (by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact h.fixed_mono (Finset.subset_insert x s) (by omega) ((ρ.mem_selected p).mp ha)
      · exact h.fixed_self (by omega) hy')
  have hle := h.lift_anti (s := {x,a}) (by simp [Finset.insert_subset_iff]) ht
  rw [he] at hle
  intro y hy
  exact (ρ.mem_selected p).mpr (hle.trans ((ρ.mem_selected p).mp hy))

end Covers

end GI.RightAction
