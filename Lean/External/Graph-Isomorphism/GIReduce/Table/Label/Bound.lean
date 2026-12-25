module

public import GIReduce.Table.Label.GroupPrice
public import GIReduce.Table.Label.RefinePrice

@[expose] public section

/-!
# Total sparse label bound

Let a bound the active set and b bound the product of the transversal
indices along a path. The call count and local work are bounded by
b³ (2a − 1) times the polynomial per cell and the original table volume.
In particular, when the active set and expanded row counts fit the
chosen scale, and b does as well, a fixed polynomial suffices.
-/

namespace GI.Tables.Label.Scheme

open GI.Faithful GI.Tables.Fixed

variable {G H I J : Type} [Group G] [Group H] {s d W a b : ℕ}
    {R : Numbered d s G} {r : Rates} {t : Tables.Input G} {M K : Subgroup H}
    (S : Scope R H) (h : Scale R r t W) (hd : 1 ≤ d) (f : Replies R r t)
    (D : Scheme H M K) (hp : D.BoundedBy d W) [DecidableEq I] [DecidableEq J]

include h hp

theorem priced : Worker.Priced f (D.run (I := I) (J := J) S r t hd) W D := by
  induction D generalizing I J with
  | point p => exact p.priced S h hd f hp
  | group n le low high ih₁ ih₂ =>
    rw [BoundedBy] at hp
    exact groupStep_priced S h n _ _ f le low high hp.1
      (low.compact S r t hd f) (ih₁ hp.2.1) (ih₂ hp.2.2)
  | refine e child ih =>
    let := S.base.injective.decidableEq
    rw [BoundedBy] at hp
    exact refineStep_priced S h hd f e child _ hp.1 hp.2.1 (ih hp.2.2.2)

variable (he : D.Fits a b) (L : Side H I) (B : Side H J) (c : Grid H I J)
    (hl : L.rows.length * b ≤ W) (hr : B.rows.length * b ≤ W) (hc : Small s c)

include he hl hr hc

theorem weighted :
    Query.Within (fun q => q.val.measure R) f (D.run S r t hd L B c)
      ⟨price W (b ^ 3 * (2 * a - 1)) (L.volume B),
       price W (b ^ 3 * (2 * a - 1)) (L.volume B), W ^ 26⟩ := by
  obtain ⟨hx,hy⟩ := he.bounds.2.2
  have hu := Nat.mul_le_mul_right (L.volume B) (Nat.mul_le_mul_right (W ^ 34) hy)
  exact Charges.raise (D.priced S h hd f hp L B c
    ((Nat.mul_le_mul_left _ hx).trans hl) ((Nat.mul_le_mul_left _ hx).trans hr) hc)
    hu hu le_rfl

theorem within (ha : a ≤ W) (hb : b ≤ W) :
    Query.Within (fun q => q.val.measure R) f (D.run S r t hd L B c)
      ⟨W ^ 41, W ^ 41, W ^ 26⟩ := by
  have hb' := he.bounds.2.1
  have hv : L.volume B ≤ W ^ 2 :=
    max_le (Nat.one_le_pow _ _ h.one)
      (Size.mul (Size.one ((Nat.le_mul_of_pos_right _ hb').trans hl))
        (Size.one ((Nat.le_mul_of_pos_right _ hb').trans hr)))
  have hz := (Nat.sub_le (2*a) 1).trans (Size.mul (Size.one h.two) (Size.one ha))
  have hn := Size.mul (Nat.pow_le_pow_left hb 3) hz
  have hu := Size.mul (Size.mul hn (le_refl (W ^ 34))) hv
  exact Charges.raise (D.weighted S h hd f hp he L B c hl hr hc) hu hu le_rfl

end GI.Tables.Label.Scheme
