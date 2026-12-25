module

public import GITheory.Group.Height.Alignment.Positions
public import GITheory.Group.Height.Alignment.Distinguished

@[expose] public section

/-!
# Exact price on a surviving position orbit

Reading a coordinate before or after restriction to the supported
product gives the same permutation of the positions. The full height
of the main projection is the simple price plus that position height.
Consequently the size comparison also works at a linked target row.
-/

namespace GI.Height.Alignment.Independent

open Simple Subgroup

variable {P T I : Type} [Group P] [Finite P] [Group T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] [Nonempty I] {F A : Subgroup P} [F.Normal]
    {t j s : ℕ} {p : I → F →* T} {e : T ≃* alternatingGroup (Fin t)}
    {hw : residual j A ≤ F.comap A.subtype} {u : I → Finset (Fin t)}
    (h : Independent p e hw s u) (r : Proper.Row p)

include h r

theorem action_height :
    height (Main (residual j A)) =
      Alternating.price s + height ((indexPerm r.equiv).comp A.subtype).range := by
  let L := alternatingGroup (Fin s)
  have h7 : 7 ≤ Nat.card (Fin s) := by rw [Nat.card_fin]; exact h.survives.lower
  have h5 : 5 ≤ Nat.card (Fin s) := by omega
  have hs : 5 ≤ s := by rwa [Nat.card_fin] at h5
  have := alternatingGroup.isSimpleGroup h5
  have := GI.Alternating.perfect h5
  have he : indexPerm h.row.equiv = (indexPerm r.equiv).comp A.subtype := by
    apply MonoidHom.ext
    intro a
    apply Equiv.Perm.ext
    intro i
    apply (h.row.position _ _ _).mpr
    intro x
    rw [h.toSupports.project_one,h.toSupports.project_one,MonoidHom.comp_apply,
      reading,MonoidHom.comp_apply,restrict_commute]
    exact r.transport _ _ _
  have ht : ¬ TypeI L := mt (typeI_alt hs (MulEquiv.refl L)).mp h.survives.late
  have ho : IsMulCommutative (Outer L) := alternating_outer_abelian h7 (MulEquiv.refl L)
  have hv : price L = Alternating.price s := price_alt hs (MulEquiv.refl L)
  have hp : 2 ≤ price L := by
    rw [hv]
    have := Alternating.positive hs
    unfold Alternating.price multiplier
    omega
  rw [← he,← hv]
  apply le_antisymm (main_price h.row h.centerless ho ht hp)
  have hb := position_budget (j := j+1) h.row (fun i =>
    (residual.witness h.bounded).2.2 _ _ (h.row.onto i))
  rw [← h.full_height]
  exact hb.trans (Nat.lt_of_not_ge (mt height.le_iff.mp h.high))

variable {H J Q S : Type} [Group H] [Finite H] [Finite J] [Nonempty J]
    [Group Q] [Finite Q] [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S]
    {B : Subgroup Q} [B.Normal] {q : J → B →* S} {t' : ℕ}

/-- Transfer the near-full orbit and degree bounds through an identification
of the position images. Both heights are evaluated at the original parents. -/
theorem transfer_fraction (b : Proper.Row q) (ht : 5 ≤ t')
    (v : S ≃* alternatingGroup (Fin t')) (hs : s ≤ t') (hd : Nat.card I ≤ Nat.card J)
    (hm : mass Q ≤ mass H) (hp : ∀ i, Paid (height H) (q i))
    (ha : height ((indexPerm r.equiv).comp A.subtype).range ≤ height (indexPerm b.equiv).range)
    (hΦ : potential H ≤ potential (Main (residual j A)) + Real.logb 2 (1 + 1/2^13)) :
    Fraction (Nat.card J) (Nat.card I) t' s := by
  apply h.transferred hd hs _ _ hΦ
  · rw [← Alternating.mass_eq ht v]
    exact b.mass_lower.trans hm
  rw [h.action_height r]
  have hu := position_budget b hp
  rw [price_alt ht v] at hu
  exact (Nat.add_le_add (Alternating.price_mono ((by decide : 2 ≤ 7).trans h.survives.lower) hs)
    ha).trans hu

end GI.Height.Alignment.Independent
