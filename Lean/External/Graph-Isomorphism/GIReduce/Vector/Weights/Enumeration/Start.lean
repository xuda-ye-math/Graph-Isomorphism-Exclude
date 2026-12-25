module

public import GIReduce.Vector.Weights.Enumeration.Price
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Local

@[expose] public section

/-!
# Starting a mixed enumeration from an ordered presentation

An extra binary digit in the degree parameter accommodates the
height of the position list in the depth bound.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Vector.Enumeration

open GI.Selection GI.Primitive BudgetTest Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport

def raised (s : Scales) : Scales := ⟨2*s.d+2⟩

theorem raised_r (s : Scales) : (raised s).r = s.r + 1 := by
  change Nat.clog 2 (2*s.d+2+2) = _ + 1
  rw [Nat.clog_of_two_le (by decide : 1 < 2) (by omega)]
  congr 1
  unfold Scales.r
  congr 1
  omega

theorem raised_size (s : Scales) : s.d ≤ (raised s).d := by
  change s.d ≤ 2*s.d+2
  omega

theorem raised_height (s : Scales) {m ℓ : ℕ} (hm : m ≤ s.d^10)
    (hℓ : ℓ ≤ 100000*s.r^2) : ℓ + height m ≤ 100000*(raised s).r^2 := by
  have hd : s.d < 2^s.r := lt_of_lt_of_le (by omega : s.d < s.d+2)
    (Nat.le_pow_clog (by decide) _)
  have hp : m < 2^(s.r*10) := by
    rw [pow_mul]
    exact hm.trans_lt (Nat.pow_lt_pow_left hd (by decide))
  have h := height_of_lt (Nat.mul_pos s.r_pos (by decide)) hp
  rw [raised_r]
  nlinarith

variable {G P ι F : Type} {m ℓ : ℕ} [Group G] [DecidableEq ι] [Field F]
    (N : Node.{0} G ι P F (ℓ+height m)) (s : Scales)
    (hi : Function.Injective N.R.domain.anchor) (hl : 0 < ℓ)
    (hd : 5 ≤ s.d) (hm : N.degree = m) (hx : m ≤ s.d^10)
    (ht : ℓ ≤ 100000*s.r^2) (hg : Gamma s.d N.initialGroup)

theorem size_class (hg : Gamma s.d N.initialGroup) : Sizes (raised s).d N.initialGroup :=
  fun S _ _ hs hn => (Sizes.of_gamma hg S hs hn).trans (Nat.factorial_le (raised_size s))

def rootGuide : Guide ι P (ℓ+height m) where
  W := makePlan N (raised s) N.localWidths (hd.trans (raised_size s)) (size_class N s hg)
    (hm.le.trans (hx.trans (Nat.pow_le_pow_left (raised_size s) _)))
    (hm.le.trans ((height_bound _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ ℓ))))
    (Nat.add_pos_left hl _) (raised_height s hx ht)
  finiteZ := N.finiteX
  size := rfl
  anchor := ⟨N.R.domain.anchor,hi⟩
  width := N.width N.localWidths

theorem root_good : (rootGuide N s hi hl hd hm hx ht hg).Good N :=
  ⟨le_rfl,N.localWidths_valid (Nat.add_pos_left hl _),N.start,fun _ => rfl,fun _ => rfl⟩

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G] [Finite F]
    {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (e : Basis (Fin k) (ZMod p) F)

def enumerate : Dispatch.Result N.solutions 0
    (price (omegaSum (N.width N.localWidths)) (raised s)) := by
  let A := rootGuide N s hi hl hd hm hx ht hg
  let ops := Operations.ofFieldBasis.{0} P e
  have hp := Nat.add_pos_left hl (height m)
  have h := hm.le.trans ((height_bound m).le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ ℓ)))
  let z := A.rule.execute ops e hp N h
  refine ⟨z.answer,z.sound,A.rule.requests ops e hp ⟨N,h⟩,?_⟩
  rw [add_zero,zero_add,mul_one]
  exact (A.requests ops e hp (root_good N s hi hl hd hm hx ht hg) h).trans A.clock_le

end GI.Position.Batches.Mixed.Vector.Enumeration
