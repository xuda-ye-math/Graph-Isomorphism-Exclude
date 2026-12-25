module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Detect

@[expose] public section

/-! # Certifying the nonalternating branch by three failed searches -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeFactorPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.RelativeCascade (allowance capacity)

open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
namespace Work
variable (z : Problem) (t : Request z)

abbrev small {m : ℕ} (c : SmallAlt.Plan m) : Option ((seed z t).T ≃* Alt m) :=
  letI := (seed z t).equality
  letI : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  c.search (Factors.domain (seed z t)) (seed z t).generators (seed z t).generates

theorem excluded :
    (detected z t = none ∧ small z t SmallAlt.seven = none ∧ small z t SmallAlt.eight = none) ↔
      ¬letters z t := by
  let w := seed z t
  let _ := w.equality
  have : Finite z.x.H := Finite.of_injective z.x.D.base.action z.x.D.base.injective
  let D := Factors.domain w
  constructor
  · rintro ⟨a,b,c⟩
    exact Delta.excluded D w.generators w.generates a b c
  intro hn
  refine ⟨?_,(SmallAlt.seven.none_iff D w.generators w.generates).mpr
    (fun e => hn ⟨7,le_rfl,e⟩),(SmallAlt.eight.none_iff D w.generators w.generates).mpr
    (fun e => hn ⟨8,by decide,e⟩)⟩
  cases a : detected z t with
  | none => rfl
  | some k =>
    obtain ⟨hk,e⟩ := (Detect.recognize_iff D w.generators w.generates).mp a
    exact (hn ⟨k,by omega,e⟩).elim

end Work

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
