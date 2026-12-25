module

public import GIReduce.Table.Fixed.Split.Grow

@[expose] public section

/-!
# Complete splitting by enumerating a single quotient

The normal endpoints need not be adjacent. Their orders are computed
by sifting. Enumerating one representative of each coset in the upper
group then gives a list which meets every intermediate normal subgroup
outside the lower endpoint. On the full initial image this list is
strictly larger than the existing image cap.
-/

namespace GI.Tables.Fixed.Node

open GI.ChiefStep GI.Bound

variable {d k : ℕ} {x : ImageTask d k} (B U : Node x)

theorem card_mul (h : B.group ≤ U.group) :
    Nat.card B.group * Nat.card (sectionGroup B.group U.group) = Nat.card U.group := by
  let q := QuotientGroup.mk' B.group
  let f := q.subgroupMap U.group
  have hk : Nat.card f.ker = Nat.card B.group := by
    rw [← Subgroup.card_map_of_injective (K := f.ker) U.group.subtype_injective]
    change Nat.card (((q.subgroupMap U.group).ker).map U.group.subtype) = _
    rw [Subgroup.ker_subgroupMap, Subgroup.subgroupOf_map_subtype,
      show q.ker = B.group from QuotientGroup.ker_mk' _, inf_eq_left.mpr h]
  have he := QuotientGroup.quotientKerEquivOfSurjective f (q.subgroupMap_surjective U.group)
  rw [← hk, ← Nat.card_congr he.toEquiv, ← Subgroup.index_eq_card]
  exact f.ker.card_mul_index

def width := (Scope.self x.base).order U.gens / (Scope.self x.base).order B.gens

theorem width_exact (h : B.group ≤ U.group) :
    B.width U = Nat.card (sectionGroup B.group U.group) := by
  rw [width, Scope.order_exact, Scope.order_exact, U.generated, B.generated, ← B.card_mul U h,
    Nat.mul_div_cancel_left _ Nat.card_pos]

def enumerate (h : B.group ≤ U.group) : Transversal B.group U.group :=
  letI := B.membership
  Transversal.build U.gens U.generated (B.width U) (B.width_exact U h).ge

theorem count (h : B.group ≤ U.group) : (B.enumerate U h).reps.length = B.width U :=
  (B.enumerate U h).length.trans (B.width_exact U h).symm

theorem hits (L : Transversal B.group U.group) : B.Hits U L.reps := by
  intro K _ hb hu
  obtain ⟨y, hy, hb'⟩ := Set.exists_of_ssubset
    (show (B.group : Set x.P) ⊂ K from hb)
  obtain ⟨r, hr, he⟩ := L.covers y (hu.le hy)
  have hq : r / y ∈ B.group := QuotientGroup.eq_iff_div_mem.mp he
  refine ⟨r, hr, ?_, ?_⟩
  · simpa using K.mul_mem (hb.le hq) hy
  · intro hr'
    exact hb' (by simpa [div_eq_mul_inv] using B.group.mul_mem (B.group.inv_mem hq) hr')

def exhaustive (h : B.group < U.group) : Verdict B U :=
  B.decideBy U h (B.enumerate U h.le).reps (B.hits U _)

variable (x)

theorem full_width : (bot x).width (top x) = Nat.card x.P := by
  have h := (bot x).card_mul (top x) (proper x).le
  rw [← width_exact _ _ (proper x).le] at h
  simpa only [bot, top, Subgroup.card_bot, Subgroup.card_top, Nat.one_mul] using h

theorem full_exceeds :
    (imageCap k).eval (Scales.mk d).P x.N <
      ((bot x).enumerate (top x) (proper x).le).reps.length := by
  rw [count, full_width]
  exact x.order

end GI.Tables.Fixed.Node
