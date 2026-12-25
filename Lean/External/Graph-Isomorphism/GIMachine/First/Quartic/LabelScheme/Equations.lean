module

public import GIMachine.First.Quartic.LabelScheme.Job

@[expose] public section

/-!
# Profile equations through the budget casts

Changing a proof budget or transporting equal subgroups does not change
a serialized plan. These equations keep the conditional removal of a
redundant refinement explicit.
-/

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed First.Labels
open GI.Faithful (Numbered)

section

variable {G H : Type} [Group G] [Group H] {s d n W a b c : ℕ}
    {R : Numbered d s G} {M K P Q : Subgroup H}
    {ρ : RightAction H (Fin n)} {A B : Finset (Fin n)}
    (S : Scope R H)

private theorem cast_size {a' : ℕ} (z : Built M K d W a b) (h : a = a') :
    profile S.base (cast (congrArg (fun v => Built M K d W v b) h) z).plan =
      profile S.base z.plan := by
  cases h
  rfl

private theorem cast_groups (z : Built P Q d W a b) (hm : P = M) (hk : Q = K) :
    profile S.base (cast (congrArg₂ (fun U V => Built U V d W a b) hm hk) z).plan =
      profile S.base z.plan := by
  cases hm
  cases hk
  rfl

theorem refined (e : Refinement M K P Q) {hp : e.lower.gens.length ≤ W}
    {hq : e.upper.gens.length ≤ W} {hi : e.reps.length ≤ W} {he : P = M → Q = K}
    (child : Built P Q d W a b) {hb : e.reps.length * b ≤ c} :
    profile S.base (Built.refine e hp hq hi he child hb).plan =
    (if 2 ≤ e.reps.length then Codec.nat.put 2 ++ frame (Restriction.refineData S.base e)
      else []) ++ profile S.base child.plan := by
  unfold Built.refine
  split
  · simp only [profile,refineWord,pair,List.append_assoc]
  · rename_i ht
    dsimp only
    rw [cast_groups S _ (e.valid.eq_of_one ht) (he (e.valid.eq_of_one ht))]
    rfl

theorem grouped {T : Subgroup H} (z : Label.Input ρ A M K T)
    {hs : s ^ 2 ≤ W} {hb : B ⊆ A}
    (lo : Built M (middle ρ B M T) d W (A \ B).card b)
    (hi : Built (middle ρ B M T) K d W B.card b) :
    profile S.base (z.partition S hs hb lo hi).plan =
      (Codec.nat.put 1 ++ frame
        (Restriction.groupData S.base (z.common.intermediate S ρ B z.actors))) ++
        pair (profile S.base lo.plan) (profile S.base hi.plan) := by
  unfold Label.Input.partition
  dsimp only
  rw [cast_size S _ (show (A \ B).card + B.card = A.card by
    rw [Finset.card_sdiff_of_subset hb,Nat.sub_add_cancel (Finset.card_le_card hb)])]
  simp only [Built.partition,profile,groupWord,pair,List.append_assoc]

end

namespace Piece

variable {F : Basis} (x : Piece F)

theorem fixed_single (hm : x.M ≤ F.ρ.atPoints x.A) (hs : x.A.card = 1) :
    profile F.S.base (x.fixedPlan hm) = pointWord (Subset.Domain.single x.A hs).val := by
  rw [fixedPlan,Label.Input.fixed,dite_eq_left hs]
  rfl

theorem cluster_single (hs : x.A.card = 1) :
    profile F.S.base x.clusterPlan = pointWord (Subset.Domain.single x.A hs).val := by
  have he : (x.A.image F.P.parent).card ≤ 1 := Finset.card_image_le.trans hs.le
  rw [clusterPlan,Label.Input.clustersOn,dite_eq_left he]
  dsimp only [Label.Input.localListed]
  rw [dite_eq_left hs]
  rfl

end Piece

theorem Job.single (j : Job) (hs : j.part.A.card = 1) :
    j.answer = pointWord (Subset.Domain.single j.part.A hs).val := by
  unfold answer
  split
  · exact j.part.fixed_single _ hs
  · exact j.part.cluster_single hs

end GI.RAM.First.Quartic.LabelScheme
