module

public import GITheory.Group.Linear.Family.Except

@[expose] public section

/-!
# Commuting perfect factors on a simple constituent

Each deletion at least halves the dimension. Passing to a minimal
nonzero constituent of the remaining family preserves every active
factor, so the estimate iterates down to the empty family.
-/

namespace GI.Linear.Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Group.IsPerfect (G i)]
    {F : Type*} [Field F] [DecidableEq ι]

theorem Simple.rank_floor {V : Type*} [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V]
    {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[F] V)} (hs : Simple s f)
    (ha : Active s f) (hc : Commuting s f) : 2^s.card ≤ Module.finrank F V := by
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨W,hw,_,hpos,hhalf⟩ := hs.half ha hc hi
    obtain ⟨U,hu,hle,hb,hs'⟩ := constituent hw (fun h =>
      hpos.ne' (Submodule.finrank_eq_zero.mpr h))
    have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hb
    have ha' := hs.restrict_active ha hc (Finset.erase_subset i s) hu hb
    have hc' := hu.restrict_commuting (hc.mono (Finset.erase_subset i s))
    have hrest := hs'.rank_floor ha' hc'
    rw [← Finset.card_erase_add_one hi,pow_succ']
    exact (Nat.mul_le_mul_left 2 (hrest.trans (Submodule.finrank_mono hle))).trans hhalf
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty,pow_zero]
  exact Module.finrank_pos
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

end GI.Linear.Family
