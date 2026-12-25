module

public import GIReduce.Bound.Ordinary.Layers.Blocked

@[expose] public section

/-!
# Enlarging the ordinary request and work bounds

The original top bound and the index exponent remain unchanged.
All new faithful requests use the original composition parameter.
The polynomial in the request scale is independent of the price
exponents for the affine service and local work.
-/

namespace GI.Faithful.Ordinary

open GI.Bound GI.Faithful.Ordinary.Layers

namespace Rules

variable (c : Rules) (a b e : ℕ)

def enlarged (p : Prices) (base : Monomial) : Rules :=
  ⟨p,c.ambient,base,c.index⟩

def withLayers : Rules := c.enlarged
    { work := (triple.product (scanPrice a e)).plus
        ((returnCost a b e).plus c.prices.work)
      calls := triple.plus c.prices.calls
      bits := packetPrice.plus ((Perfect.bits a).plus c.prices.bits) }
    (Perfect.base a c)

variable {d : ℕ} (j : Internal d)

theorem layer_bits :
    packetPrice.eval (Scales.mk d).P j.measure + ((Perfect.bits a).eval (Scales.mk d).P j.measure +
      c.prices.bits.eval (Scales.mk d).P j.measure) ≤
      (c.withLayers a b e).prices.bits.eval (Scales.mk d).P j.measure := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := (Scales.mk d).P_pos
  exact (Nat.add_le_add_left (Monomial.plus_eval _ _ ht hn) _).trans
    (Monomial.plus_eval _ _ ht hn)

theorem layer_calls :
    j.measure^3 + c.prices.calls.eval (Scales.mk d).P j.measure ≤
      (c.withLayers a b e).prices.calls.eval (Scales.mk d).P j.measure := by
  rw [← triple_eval (Scales.mk d).P]
  exact Monomial.plus_eval _ _ (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans j.min_measure)

theorem layer_work :
    j.measure^3 * (scanPrice a e).eval (Scales.mk d).F j.measure +
      ((returnCost a b e).eval (Scales.mk d).F j.measure + c.prices.work.eval (Scales.mk d).F j.measure) ≤
      (c.withLayers a b e).prices.work.eval (Scales.mk d).F j.measure := by
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have ht := (Scales.mk d).F_pos
  rw [← triple_eval (Scales.mk d).F,← Monomial.product_eval]
  exact (Nat.add_le_add_left (Monomial.plus_eval _ _ ht hn) _).trans
    (Monomial.plus_eval _ _ ht hn)

def access (ord : Simple.ExceptionalOrder.{0} d a) (V : Inflated.AffineSolver d c.index)
    (hp : V.Priced b) : Access c (c.withLayers a b e) j a b where
  support :=
    { bits := (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (c.layer_bits a b e j))
      degree := le_rfl }
  order := ord
  affine := V
  price := hp
  packet := (Nat.le_add_right _ _).trans (c.layer_bits a b e j)
  ambient := by rw [withLayers,enlarged]
  index := by rw [withLayers,enlarged]

theorem enlarged_base (N : ℕ) (h : 0 < N) :
    c.base.eval (Scales.mk d).P N ≤ (c.withLayers a b e).base.eval (Scales.mk d).P N := by
  change _ ≤ (Perfect.base a c).eval (Scales.mk d).P N
  rw [Perfect.base,Monomial.product_eval]
  exact Nat.le_mul_of_pos_right _ (Monomial.pos _ (Scales.mk d).P_pos h)

def includeRequest (F : Frame j) (z : F.Request c) : F.Request (c.withLayers a b e) :=
  ⟨z.val,z.property.bits.trans ((Nat.le_add_left _ _).trans
    ((Nat.le_add_left _ _).trans (c.layer_bits a b e j))),by
      rw [withLayers,enlarged]
      exact z.property.top,
    z.property.degree.trans (Nat.mul_le_mul_left _
      (c.enlarged_base a b e _ (Nat.succ_pos _))),by
      rw [withLayers,enlarged]
      exact z.property.index⟩

end Rules
end GI.Faithful.Ordinary
