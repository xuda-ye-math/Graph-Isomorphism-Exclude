module

public import GIReduce.Bound.Inflation.Factor
public import GIReduce.Bound.Inflation.Affine
public import GIReduce.Bound.Solvable.PairSize

@[expose] public section

/-!
# Characteristic and order of a small elementary section

A nonidentity vector generates a simple subgroup of prime order.
The composition bound on the current quotient embeds this subgroup
in Sym d. The logarithm of the vector space order is bounded by the
same index that occurs in the original projection question.
-/

namespace GI.Faithful.Layer.Slice

open Subgroup
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k N : ℕ} {J : TopBase d} (B U : Slice J)
    (hb : J.cover.denominator ≤ B.group)

include hb in
theorem characteristic_parameter [v : B.VectorLayer U] : B.characteristic U ≤ d := by
  have hg : GammaHat d B.cover.denote := (B.enlarge hb).classBound
  have := B.nontrivial U v.strict
  obtain ⟨x,hx⟩ := exists_ne (1 : B.factor U)
  have ho := (v.prime.eq_one_or_self_of_dvd (orderOf x)
    (orderOf_dvd_of_pow_eq_one (v.powers x))).resolve_left (mt orderOf_eq_one_iff.mp hx)
  have hc : Nat.card (zpowers x) = B.characteristic U := (Nat.card_zpowers x).trans ho
  have := isSimpleGroup_of_prime_card hc
  obtain ⟨f,hf⟩ := ((hg.subgroup (B.factor U)).subgroup (zpowers x)).simple
  have hd := card_dvd_of_injective f hf
  rw [hc,Nat.card_perm,Nat.card_fin] at hd
  exact v.prime.dvd_factorial.mp hd

theorem section_order (t : TopQuestion d) (B U : Slice t.J)
    (hb : t.J.cover.denominator ≤ B.group) (hs : SmallIndex k N t) (he : t.J.cyclicLifts = []) :
    Nat.card (B.factor U) ≤ 2 ^ ((d + 2 + Nat.clog 2 N)^k) := by
  apply le_trans (B.factor U).card_le_card_group
  let f := t.J.cover.descend B.cover.project (hb.trans B.cover.ker_project.ge)
  have hu : Function.Surjective f := by
    intro y
    obtain ⟨g,rfl⟩ := B.cover.project_surjective y
    exact ⟨t.J.cover.project g,rfl⟩
  have ht := hs.2
  rw [TopBase.logIndex,← Subgroup.index_eq_card,← TopBase.cyclicIndex_eq,t.J.empty_index he,
    TopBase.order_eq] at ht
  exact (Nat.card_le_card_of_surjective f hu).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) ht))

end GI.Faithful.Layer.Slice
