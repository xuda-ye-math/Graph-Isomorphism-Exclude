module

public import GIReduce.LogSquared.Positions.MixedTests

@[expose] public section

/-!
# Compute the mixed join by one scan of subsets and reciprocal frames
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

variable {G X U I P : Type} [Group G] [Group U] [DecidableEq G] [DecidableEq X]
    [Fintype P] [DecidableEq P] (A : Named G I)
    [∀ i, Fintype (A.V i)] [∀ i, DecidableEq (A.V i)]
    [∀ i, Fintype (A.covectors i)] [∀ i, DecidableEq (A.covectors i)]
    (f : G →* Wreath U X) (R : GI.Service.Domain G P)
    (a : X → P) (ha : ∀ x, (slots f).idle x = R.ρ.stabilizer (a x))
    (xs : List X) (hx : ∀ x, x ∈ xs) (l : List G) (hl : listGroup l = ⊤)
    [Fintype I]
    (B : A.Catalogue) (r s : ℕ)

def generators := Terminal.merge R (terminal A f R a ha xs hx l hl B) (schedule A xs B r s)

omit [Fintype I] in
theorem size : (generators A f R a ha xs hx l hl B r s).length ≤ Fintype.card P^2 :=
  Terminal.merge_bound _ _ _

theorem generated [Fintype X] :
    listGroup (generators A f R a ha xs hx l hl B r s) = join A f r s := by
  have : Finite G := Finite.of_injective _ R.faithful
  have hm := card_le_degree_pow _ R.faithful
  rw [Nat.card_eq_fintype_card (α := P),← pow_two] at hm
  rw [generators,Terminal.merge_eq]
  apply le_antisymm
  · refine iSup_le fun p => iSup_le fun hp => ?_
    rw [terminal_eq]
    obtain ⟨hc,he⟩ := (schedule_iff A xs hx B r s p).mp hp
    have ht := Terminal.last_le (cut A f p) (Fintype.card P^2)
    refine into_join A f ⟨Terminal.perfect _ _ ((cut A f p).card_le_card_group.trans hm),
      (A.movement_le (ht.trans inf_le_right)).trans he⟩ ?_
    exact (Finset.card_le_card ((inside_iff (slots f) p.1 _).mp
      (ht.trans inf_le_left))).trans hc
  refine iSup_le fun H => iSup_le fun h => iSup_le fun hc => ?_
  obtain ⟨y,hy,he⟩ := (A.frame_iff H _).mp h.2
  have := h.1
  let p := ((slots f).support H,y)
  refine le_iSup_of_le p (le_iSup_of_le ((schedule_iff A xs hx B r s p).mpr ⟨hc,hy⟩) ?_)
  rw [terminal_eq]
  exact Terminal.contains _ _ H
    (le_inf ((inside_iff (slots f) p.1 H).mpr (Finset.Subset.refl _)) he)

end Mixed
end GI.LogSquared.Positions
end
