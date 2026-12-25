module

public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterFiber

@[expose] public section

/-!
# Generating all position permutations

Mask the outer permutation on one color class at a time.
Only colors occurring at actual positions are needed. This
also works for infinite color types and empty domains.
-/

namespace GI.Position.Batches.Mixed.Layout

open Equiv

variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
    (Y : Layout G X ι) (xs : List X) (h : ∀ x, x ∈ xs)
    (H : Subgroup Y.ambient) (hs : ∀ x, listGroup (Y.fiberList (Y.color x) xs) ≤ H)

include h hs in
theorem mask_mem (g : Y.ambient) (x : X) :
    Wreath.blockMap G X (mask g.val.outer (Y.fiber (Y.color x))
      (Y.stable_fiber (Y.color_eq g) _)) ∈ H.map Y.ambient.subtype := by
  let u := Y.color x
  let σ := g.val.outer.subtypePerm (p := fun y => y ∈ Y.fiber u)
    (Y.stable_fiber (Y.color_eq g) _)
  apply Subgroup.map_mono (f := Y.ambient.subtype) (hs x)
  change extend G (Y.fiber u) σ ∈ _
  apply Y.extend_mem_list u xs h σ
  intro hu
  exact (Perm.sign_ofSubtype σ).symm.trans (Y.letter_sign g u hu)

include h hs in
theorem block_partial (g : Y.ambient) (S : Finset X) :
    ∃ σ : Perm X, Wreath.blockMap G X σ ∈ H.map Y.ambient.subtype ∧
      ∀ x, σ x = if Y.color x ∈ S.image Y.color then g.val.outer x else x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by rw [map_one]; exact Subgroup.one_mem _,fun x => by simp⟩
  | @insert a S _ ih =>
    obtain ⟨σ,hσ,hx⟩ := ih
    by_cases ha : Y.color a ∈ S.image Y.color
    · exact ⟨σ,hσ,fun x => by rw [Finset.image_insert,Finset.insert_eq_of_mem ha,hx]⟩
    let τ := mask g.val.outer (Y.fiber (Y.color a)) (Y.stable_fiber (Y.color_eq g) _)
    refine ⟨σ*τ,?_,?_⟩
    · rw [map_mul]
      exact Subgroup.mul_mem _ hσ (Y.mask_mem xs h H hs g a)
    intro x
    rw [Perm.mul_apply,Finset.image_insert]
    by_cases hc : Y.color x = Y.color a
    · have ht : τ x = g.val.outer x := mask_in _ ((Y.mem_fiber _ _).mpr hc)
      rw [ht,hx,Y.color_eq,hc,ite_eq_right ha,ite_eq_left (Finset.mem_insert_self _ _)]
    have ht : τ x = x := mask_out _ (fun he => hc ((Y.mem_fiber _ _).mp he))
    simp only [ht,hx,Finset.mem_insert,hc,false_or]

include h hs in
theorem block_mem (g : Y.ambient) :
    Wreath.blockMap G X g.val.outer ∈ H.map Y.ambient.subtype := by
  obtain ⟨σ,hσ,hx⟩ := Y.block_partial xs h H hs g Finset.univ
  have he : σ = g.val.outer := Perm.ext fun x =>
    (hx x).trans (ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  exact he ▸ hσ

end GI.Position.Batches.Mixed.Layout
