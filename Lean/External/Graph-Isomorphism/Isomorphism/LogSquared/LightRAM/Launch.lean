module

public import Isomorphism.LogSquared.LightRAM.Select

@[expose] public section

/-! # Supply the actual ordered hierarchy and coordinate frame at the initial node -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.Position GI.Position.Batches.Mixed GI.Selection GI.Primitive BudgetTest Module
open Vector.Enumeration

variable {G P ι F : Type} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
    (N : Node.{0} G ι P F t) (s : Scales) (hi : Function.Injective N.R.domain.anchor)
    (hd : 5 ≤ s.d) (hg : Gamma s.d N.initialGroup) (hD : N.degree ≤ s.d^10)
    (hp : N.degree ≤ 2^t) (ht : 0 < t) (ht' : t ≤ 100000*s.r^2)

variable [Fintype P] [DecidableEq P] [DecidableEq G] [Finite G]
    [DecidableEq F] [Finite F] {p k b m ℓ : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (e : Basis (Fin k) (ZMod p) F) (v : P ≃ Fin b) (aux : GI.Auxiliary.Solver.{0,0} F)
    (hl : 0 < ℓ) (eq : t = ℓ + height m)

local notation "J" => launch N s hi hd hg hD hp ht ht' e v (@aux) hl eq

def launchSource (hm : N.degree ≤ m) : Source (J) := by
  subst t
  exact ⟨N.R.positionsDomain,N.imageGens,N.imageGens_top,Sizes.of_gamma hg,
    fun _ _ => rfl,hm⟩

theorem launch_injective : Function.Injective (J).frame := by
  subst t
  exact N.b.equivFun.injective

theorem launch_deg : (J).N.degree = N.degree := by
  subst t
  rfl

theorem launch_field : (J).B.k = k ∧ (J).B.p = p := by
  subst t
  exact ⟨rfl,rfl⟩

theorem launch_dim : (J).dim = N.n ∧ (J).N.n = N.n ∧ (J).N.m = N.m := by
  subst t
  exact ⟨rfl,rfl,rfl⟩

theorem launch_width : (J).B.b = b ∧ (J).B.t = t := by
  subst t
  exact ⟨rfl,rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
