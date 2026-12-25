module

public import GIReduce.Table.Label.Policy

@[expose] public section

/-!
# Matching a mixture of sparse and natural clusters

Different orbits of clusters can have unrelated local groups. At the
last split, compare the number of active points with the width. If it
is small, use bisections on those points. Otherwise the local action
must have small order and we can stabilize the entire tuple at once.
This choice works after restriction to any subset of active points.
-/

namespace GI.Tables.Label

open GI.Faithful GI.Tables.Fixed

variable {G H : Type} [Group G] {s d n m W u : ℕ}
    {R : Numbered d s G} [Group H] {ρ : RightAction H (Fin n)}
    {σ : RightAction H (Fin m)} {A : Finset (Fin n)} {p : Layer ρ σ}

def Mixed (p : Layer ρ σ) (A : Finset (Fin n)) (d u : ℕ) : Prop :=
  ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u ∨
    ((p.children j).points.length ≤ d ∧ (A.filter (fun x => p.parent x = j)).card ≤ u)

namespace Mixed

variable (h : Mixed p A d u) (hs : s ^ 2 ≤ W) (hn : n ≤ W) (hw : allowance m u ≤ W)

include h hs hn hw in
theorem limits : Limits p s d W := by
  refine ⟨hs,hn,allowance_clusters.trans hw,fun j hj => ?_⟩
  exact min_le_of_left_le (((h j).resolve_right fun hk => hj.not_ge hk.1).trans
    (allowance_local.trans hw))

variable (S : Scope R H)

def localPlan (h : Mixed p A d u) (hl : Limits p s d W) (hu : 2 ^ u ≤ W) :
    LocalOn p A d W (3 * u) := fun {C} {M K T} z hc hs hr =>
  if hv : C.card ≤ u then
    let ht := (Nat.pow_le_pow_right (by decide) hv).trans hu
    (z.points S p hl hc ht).enlarge
      (Nat.pow_le_pow_right (by decide) (show 3 * (C.card - 1) + 0 ≤ 3 * u by omega))
  else
    let cap : Capped z.actors (tuple ρ C) Subtype.val (2 ^ u) := by
      obtain ⟨j,hj⟩ := inside_one p hc hr
      apply z.domain.stable.tuple_cap p z.actors hc hj
      apply (h j).resolve_right
      rintro ⟨_,ht⟩
      exact hv ((Finset.card_le_card (show C ⊆ A.filter (fun x => p.parent x = j) from
        fun x hx => Finset.mem_filter.mpr ⟨hs hx,hj x hx⟩)).trans ht)
    let ht : T ⊓ ρ.atPoints C ≤ (tuple ρ C).stabilizer Subtype.val := by
      rw [tuple_fixed]
      exact inf_le_right
    let y := z.stabilize S cap ht
    let hm : M ⊓ (tuple ρ C).stabilizer Subtype.val ≤ ρ.atPoints C := by
      rw [tuple_fixed]
      exact inf_le_right
    z.step S cap hl.compressed hu (y.fixed S p hl hc hm)
      (by rw [Nat.mul_one]; exact Nat.pow_le_pow_right (by decide) (by omega))

def build {M K T : Subgroup H} (h : Mixed p A d u) (hs : s ^ 2 ≤ W)
    (hn : n ≤ W) (hw : allowance m u ≤ W) (z : Input ρ A M K T) (ha : 1 ≤ A.card) :
    Built M K d W A.card (allowance m u) :=
  let hl := h.limits hs hn hw
  let l : LocalOn p A d W (3 * u) := localPlan S h hl (allowance_local.trans hw)
  let hv : (A.image p.parent).card ≤ m := (Finset.card_le_univ _).trans (Fintype.card_fin m).le
  (z.clustersOn S p hl l ha (Finset.Subset.refl _)).enlarge
    (Nat.pow_le_pow_right (by decide)
      (show 3 * ((A.image p.parent).card - 1) + 3 * u ≤ 3 * m + 3 * u by omega))

end Mixed
end GI.Tables.Label
