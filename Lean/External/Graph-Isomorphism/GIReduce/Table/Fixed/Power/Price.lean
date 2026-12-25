module

public import GIReduce.Table.Fixed.Power.Run

@[expose] public section

/-!
# Polynomial cost at any fixed positive exponent

The exponent e + 1 applies both to the abelian product and to the
starting row count. The scale is a monomial at the original packet
size. Its exponents depend on e and the fixed rates only.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}
    (R : Numbered d s G) (r : Rates) (t : Tables.Input G) (e : ℕ)

def W := (scale r e).eval (Scales.mk d).P (t.measure R)

theorem here : t.measure R ≤ (polynomial e).eval (Scales.mk d).P (t.measure R) :=
  (original R t e).trans (size R t e)

theorem small : L R r t ≤ W R r t e := by
  rw [W,scale,Monomial.substitute_eval]
  exact (PrimitiveCost.scale r 0).mono_size _ (here R t e)

theorem large : L (presentation R t e) r t ≤ W R r t e := by
  rw [W,scale,Monomial.substitute_eval]
  exact (PrimitiveCost.scale r 0).mono_size _ (size R t e)

theorem two : 2 ≤ W R r t e := (PrimitiveCost.two R t r 0).trans (small R r t e)

theorem setup_bound :
    t.measure (presentation R t e) ^ 2 * t.measure R ^ r.operation ≤ W R r t e ^ 3 :=
  Size.mul (Nat.pow_le_pow_left
    ((PrimitiveCost.packet _ _ _ _).trans (large R r t e)) 2)
    (Size.one ((PrimitiveCost.op R t r 0).trans (small R r t e)))

theorem fourth {a : ℕ} (h : a ≤ t.measure R ^ (e + 1)) :
    a ≤ t.measure (presentation R t e) ^ 4 :=
  (h.trans (enlarged R t e)).trans (Nat.le_self_pow (by decide) _)

variable {R r} (S : Scope R H) (hd : 1 ≤ d) (M : Merge r d)
    {K : Subgroup H} (D : Chain H s K)
    (ρ : RightAction H (Fin n)) (hb : K ≤ ρ.toPerm.ker) (c : Cells H n)
    (f : Replies R (rates r e) t)

theorem run_within (hm : M.Priced) (ha : D.narrow (t.measure R))
    (hcost : D.sizes.prod ≤ t.measure R ^ (e + 1)) (hpos : 1 ≤ n)
    (hn : n ≤ t.measure R ^ (e + 1)) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (run S t e hd M D ρ hb c)
      ⟨W R r t e ^ 62,W R r t e ^ 61,W R r t e ^ 13⟩ := by
  have he := D.within (scope S t e) t hd M (induced R r t e (size R t e) f) hm
    (narrow_mono D ha (original R t e)) (fourth R t e hcost) ρ hb c
    hpos (fourth R t e hn) hc
  have hu := resize_within R r t e (size R t e) _ f (question_mono R _) he
  have hl := large R r t e
  have hw := Size.plus (two R r t e) (setup_bound R r t e) (Nat.pow_le_pow_left hl 61)
  exact Charges.raise (Charges.charge _ hu) hw (Nat.pow_le_pow_left hl 61)
    (Nat.pow_le_pow_left hl 13)

end GI.Tables.Fixed.Power
