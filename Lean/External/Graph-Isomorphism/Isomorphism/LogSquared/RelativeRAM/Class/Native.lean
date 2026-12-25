module

public import Isomorphism.LogSquared.ClassRAM.Order
public import Isomorphism.LogSquared.RelativeRAM.Power.Origin

@[expose] public section

/-! # The short-class specification for every site of the installed catalogue -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeClassPlay
open GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.LogSquared.Wide.Wire.RelativeFactorPlay GI.LogSquared.Wide.Wire.RelativeRun
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local
open Star.Flags.Parts
open GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
open GI.RAM.First.Quartic.Inflation GI.RAM.ShortRead


structure Native (v : Diagram) : Prop where
  limit : v.E = (v.n+2)^40008
  fits : ∀ (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index),
    FitsSite (Scope.stabilizer v.x.D.base (v.F.tags v.ρ j.val).tableAction a).base
      (v.F.localAction v.ρ a) (v.S j.val j.isLt a)

variable (x : Fiber) {n k : ℕ} (ρ : RightAction x.H (Fin n))
    {τ : RightAction x.H (Fin k)} (F : Star.Flags.Parts τ)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : GI.CFSG) (hc : F.Copies ρ T) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)
    (hf : x.denote.ker ≤ τ.toPerm.ker) (hr : x.denote.ker ≤ ρ.toPerm.ker)

set_option exponentiation.threshold 40008 in
set_option maxHeartbeats 600000 in
theorem native_catalogue : Native (catalogue x ρ F main hc ha hn ht he hf hr) := by
  refine ⟨Eq.refl ((n+2)^40008),?_⟩
  intro j a
  exact fits_made F ρ x.D.base main (F.genuine ρ hc ha)
    (B := Wide.width x.X.d x.X.w) (Nat.one_le_pow _ _ (Nat.succ_pos _))
    (leaf_power n (by decide : 1 ≤ 40008)) (le_refl (CFSG.Scale.outerPower+1)) (port x).classBound
    hf hr
    (degree_power x.X.d ((le_max_left _ _).trans he))
    (F.catalogueTrees ρ x.D.base (port x) hc ha hf
      hr he (le_refl 40008)) j.val j.isLt a

theorem native (z : Problem) (t : RelativeFactorPlay.Request z) (main : GI.CFSG)
    (ha : ¬ Work.letters z t) : Native (diagram z t main ha) := by
  let : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  let p := Tables.Fixed.Joint.Section.ofJob z.x.D t
  exact native_catalogue (Work.inner z t) p.action (Factors.active p.seed) main
    (Factors.simple_copies p.seed) ha (p.orbits.layer.positive p.a) (Factors.active_transitive p.seed) z.he
    (VisibleTable.indices z.x.D t t.fixed)
    (VisibleTable.fixed z.x.D (Work.aligned z t) (t.fixed.trans t.kernel))

end GI.LogSquared.Wide.Wire.RelativeClassPlay
end
