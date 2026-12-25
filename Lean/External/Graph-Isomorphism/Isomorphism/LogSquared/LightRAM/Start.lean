module

public import Isomorphism.LogSquared.LightRAM.Guide
public import Isomorphism.LogSquared.LightRAM.Counters

@[expose] public section

/-! # Launch the exact weighted computation with a positive depth allowance -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive BudgetTest Module
open Vector.Enumeration GI.RAM.ShortRead

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    (N : Node.{0} G ι P F t) (s : Scales) (hi : Function.Injective N.R.domain.anchor)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G]
    [DecidableEq F] [Finite F] {p k b m ℓ : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (v : P ≃ Fin b) (aux : GI.Auxiliary.Solver.{0,0} F)
    (hl : 0 < ℓ) (eq : t = ℓ + height m)

abbrev setup (A : Guide ι P (ℓ + height m)) (hl : 0 < ℓ) (G : Type)
    [Group G] [Finite G] [DecidableEq G] : Local.Setup where
  G := G
  ι := ι
  P := P
  F := F
  p := p
  k := k
  e := e
  b := b
  v := v
  s := m
  ℓ := ℓ
  positive := hl
  policy := some A

def launch : Job := by
  subst t
  let A := nativeGuide N s hi hd hg hD hp ht ht'
  exact { B := setup e v A hl G
          A := A
          policy := rfl
          aux := @aux
          z := Vector.initial N s hd hg hD hp ht ht'
          dim := N.n
          frame := N.b.equivFun.toLinearMap }

local notation "J" => launch N s hi hd hg hD hp ht ht' e v (@aux) hl eq

theorem launch_match : (J).tracked := by
  subst t
  exact native_match N s hi hd hg hD hp ht ht'

theorem launch_size : (J).N.degree = (J).A.W.D ∧ (J).A.W.D = N.degree := by
  subst t
  exact ⟨rfl,rfl⟩

theorem launch_cost : (J).reserve = price (Vector.omegaWeight N) s.d := by
  subst t
  rfl

theorem launch_answer :
    (J).answer = Pullback.reply (EqualizerRAM.actual N.R v)
      ((Vector.initial N s hd hg hD hp ht ht').execute e aux
        (Operations.ofFieldBasis.{0} P e)).answer := by
  subst t
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
