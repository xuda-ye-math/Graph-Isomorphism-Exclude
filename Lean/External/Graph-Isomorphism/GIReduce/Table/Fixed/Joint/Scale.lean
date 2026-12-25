module

public import GIReduce.Table.Fixed.Joint.Select

@[expose] public section

/-!
# Scale of the temporary joint presentation

The label degree depends polynomially on P and 1 + log N. A coarser
polynomial in P and N bounds the joint input size, the order tests,
and the conversion of all queries. The original bound on the actual
auxiliary degree is retained for every outgoing request.
-/

namespace GI.Tables.Fixed.Joint.Cost

open GI.Faithful GI.Bound GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (r : Rates)

def scale (r : Rates) := (PrimitiveCost.scale r 0).plus r.auxiliary

def B := (scale r).eval (Scales.mk d).P (t.measure R)

def exponent (r : Rates) := 56 * (r.operation + 1)

def W := B R t r ^ (exponent r + 2)

theorem small : PrimitiveCost.B R t r 0 ≤ B R t r :=
  (Nat.le_add_right _ _).trans (Monomial.plus_eval _ _ (Scales.mk d).P_pos
    ((by decide : 2 ≤ 16).trans (t.min_measure R)))

theorem packet : t.measure R ≤ B R t r :=
  (PrimitiveCost.packet _ _ _ _).trans (small R t r)

theorem lower : 16 ≤ B R t r := (t.min_measure R).trans (packet R t r)

theorem two : 2 ≤ B R t r := le_trans (by decide) (lower R t r)

theorem degree : s + 1 ≤ B R t r :=
  (show s + 1 ≤ t.measure R by have := t.header R; omega).trans (packet R t r)

theorem work : r.localPrice.work.eval (Scales.mk d).P (t.measure R) ≤ B R t r :=
  (PrimitiveCost.work _ _ _ _).trans (small R t r)

theorem operation : t.measure R ^ r.operation ≤ B R t r :=
  (PrimitiveCost.op _ _ _ _).trans (small R t r)

theorem larger : B R t r ≤ W R t r := Nat.le_self_pow (by omega) _

theorem auxiliary :
    r.auxiliary.eval (Scales.mk d).P (Nat.clog 2 (t.measure R) + 1) ≤ B R t r := by
  have h := t.min_measure R
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos (show 2 ≤ t.measure R by omega))
  apply le_trans _ (Nat.le_add_left _ _)
  apply r.auxiliary.mono_size
  have he : t.measure R ≤ 2 ^ (t.measure R - 1) :=
    le_trans (by omega) (Binary.succ_le_pow _)
  have := Nat.clog_le_of_le_pow he
  omega

variable {R} (S : Scope R H) (x : Job s H) (z : (Section.ofJob S x).Labels)
    (hz : Fits R z.extra r t)

theorem extension : (Section.ofJob S x).extension.gens.length ≤ B R t r ^ 3 := by
  have hs := Nat.pow_le_pow_left ((Nat.le_succ _).trans (degree R t r)) 2
  exact (Section.ofJob S x).extension_length.trans (Size.add (two R t r) hs hs)

include hz in
theorem total : s + z.n + 1 ≤ B R t r ^ 2 := by
  have hn : z.n ≤ B R t r := hz.trans (auxiliary R t r)
  rw [Nat.add_right_comm]
  exact Size.add (two R t r) (Size.one (degree R t r)) (Size.one hn)

include hz in
theorem local_size : z.localInput.measure (addAuxiliary R z.extra) ≤ B R t r ^ 56 := by
  have h₂ := two R t r
  have he := Size.up h₂ (total t r S x z hz) (by decide : 2 ≤ 4)
  have hl := (lower R t r).trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  rw [show 56 = 4 * 14 from rfl,Nat.pow_mul]
  apply Size.packet _ hl he (show 0 + 1 ≤ _ from le_trans (by decide) hl)
  · rw [Tables.Input.packet,List.length_map]
    have hg := Size.one ((t.gens_le R).trans (packet R t r))
    have hz' : z.extra.gens.length ≤ B R t r ^ 3 :=
      (Extension.label_length _ _).le.trans (extension t r S x)
    simp only [addAuxiliary,productGenerators,List.length_append,List.length_map]
    exact Size.plus h₂ hg hz'
  · intro i
    exact Fin.elim0 i

theorem exponent_le : 56 ≤ exponent r := by unfold exponent; omega

include hz in
theorem basis (hn : x.n ≤ t.measure R ^ 4)
    (ha : allowance z.m z.width ≤ r.localPrice.work.eval (Scales.mk d).P (t.measure R)) :
    z.basis ((Builder.aligned x).nested S) r ≤ W R t r := by
  let b := B R t r
  let u := b ^ exponent r
  have h₂ := two R t r
  have hsmall : b ≤ u := Nat.le_self_pow (by have := exponent_le r; omega) _
  have hh : 16 ≤ b := lower R t r
  have hm := local_size t r S x z hz
  have h₁ : 16 ≤ u := hh.trans hsmall
  have h₂' : z.localInput.measure (addAuxiliary R z.extra) ≤ u :=
    Size.up h₂ hm (exponent_le r)
  have h₃ : z.localInput.measure (addAuxiliary R z.extra) ^ (internal r).operation ≤ u := by
    apply le_trans (Nat.pow_le_pow_left hm _)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by change 56 * r.operation ≤ 56 * (r.operation + 1); omega)
  have h₄ : (s + z.n) ^ 2 ≤ u := by
    have hs := Nat.pow_le_pow_left ((Nat.le_succ _).trans (total t r S x z hz)) 2
    rw [← Nat.pow_mul] at hs
    exact Size.up h₂ hs (by have := exponent_le r; omega)
  have h₅ : z.n ≤ u := (hz.trans (auxiliary R t r)).trans hsmall
  have h₆ : (z.scope ((Builder.aligned x).nested S)).gens.length ≤ u :=
    (Extension.length _ _).le.trans
      (Size.up h₂ (extension t r S x) (by have := exponent_le r; omega))
  have h₇ : (Section.ofJob S x).degree ≤ u :=
    Size.up h₂ (((x.p.count_le x.a).trans hn).trans (Nat.pow_le_pow_left (packet R t r) 4))
      (by have := exponent_le r; omega)
  apply Size.mul _ (Size.one (ha.trans (work R t r)))
  apply le_trans _ (Size.mul (le_refl (b ^ exponent r)) (Size.one (show 10 ≤ b by omega)))
  unfold Label.Orbit.basis
  change 16 + z.localInput.measure (addAuxiliary R z.extra) +
      z.localInput.measure (addAuxiliary R z.extra) ^ (internal r).operation + (s + z.n) ^ 2 + z.n + _ + (s + z.n) ^ 2 + (s + z.n) ^ 2 +
      (Section.ofJob S x).degree + (Section.ofJob S x).degree ≤ u * 10
  omega

end GI.Tables.Fixed.Joint.Cost
