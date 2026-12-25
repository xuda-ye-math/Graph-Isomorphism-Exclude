module

public import Isomorphism.LogSquared.CosetRAM.Site

@[expose] public section

/-! # Specialize the data contract to the actual nonalternating installation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CosetPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.TablesRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.FactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.PowerPlay
open GI.RAM.First.Affine.Chart.Letters

structure Real (v : Diagram) : Prop where
  genuine : v.F.Genuine v.ρ
  standard : ∀ (j : Fin v.k) (a : (v.F.tags v.ρ j.val).Index),
    Standard (Scope.stabilizer v.x.D.base (v.F.tags v.ρ j.val).tableAction a).base (v.F.localAction v.ρ a) (v.F.designated v.ρ a) (v.S j.val j.isLt a)

open Star.Flags.Parts
variable (x : Fiber) {n k : ℕ} (ρ : RightAction x.H (Fin n))
    {τ : RightAction x.H (Fin k)} (F : Star.Flags.Parts τ)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : GI.CFSG) (hc : F.Copies ρ T) (ha : ¬ GI.Simple.NaturalAlternating T)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (he : max GI.LogSquared.Models.orderPower 32 ≤ x.X.w+1)

set_option maxHeartbeats 650000 in
theorem of_install {B w : ℕ} (h : F.Genuine ρ)
    (hk : 2^k ≤ n) (hb : 1 ≤ Wide.width x.X.d x.X.w) (hl : n ≤ B)
    (hw : CFSG.Scale.outerPower+1 ≤ w)
    (trees : F.LargeTrees ρ (Wide.width x.X.d x.X.w) B) :
    Real ⟨x,n,k,ρ,τ,F,hk,ht,B,(n+2)^w,F.install ρ x.D.base main h hb hl hw trees⟩ :=
  ⟨h,fun j a => installed x.D.base ρ F main h hb hl hw trees j.val j.isLt a⟩

theorem catalogue_real : Real (catalogue x ρ F main hc ha hn ht he) := by
  unfold catalogue
  exact of_install x ρ F main ht (F.genuine ρ hc ha) _ _ _ _ _

theorem real (z : Problem) (t : FactorPlay.Request z) (main : GI.CFSG)
    (ha : ¬ Work.letters z t) : Real (diagram z t main ha) := by
  let : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  let p := Tables.Fixed.Joint.Section.ofJob z.x.D t
  exact catalogue_real (Work.inner z t) p.action (Factors.active p.seed) main
    (Factors.simple_copies p.seed) ha (p.orbits.layer.positive p.a) (Factors.active_transitive p.seed) z.he

end GI.LogSquared.Wide.Wire.CosetPlay
end
