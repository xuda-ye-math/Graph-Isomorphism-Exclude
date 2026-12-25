module

public import Isomorphism.LogSquared.RelativeRAM.Series.Branches

@[expose] public section

/-! # Enumerating a transversal only after the commutator test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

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

open GI.RAM.First.Quartic

abbrev Section.job {x : Fiber} (v : Section x) (ha : v.abelian) :
    First.Affine.Transversal.Job :=
  ⟨x.G,x.H,x.k,x.s,v.n,x.R,x.D,v.B,v.U,v.K,v.ρ,v.M,allowance x ^ 4,v.span ha⟩

variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
variable {v : ∀ i, Section (p i).x}

theorem lifts (k : Known Γ p) (h : Read Γ v) (yes : ∀ i, (v i).abelian) :
    LowerOps.Data Γ (fun i => (v i).job (yes i)) :=
  ⟨⟨h.scope.degree,h.rows,Cap.fixed_power (visible k) 4,
    h.paired (fun i => (v i).K.lower) h.low,h.paired (fun i => (v i).K.upper) h.high,
    h.columns⟩,Restrict.matrix_word (t := fun i => (v i).node.table) h.packet⟩

theorem ready (k : Known Γ p) (h : Read Γ v) (yes : ∀ i, (v i).abelian) :
    Num Γ (fun i => (v i).L.reps.length) := (lifts k h yes).count

theorem actions (k : Known Γ p) (h : Read Γ v) (yes : ∀ i, (v i).abelian) :
    Scan.Batch Γ (fun i =>
      let _ := (v i).K.membership (p i).x.D
      let _ := yes i
      (p i).x.D.base.gens.map ((p i).x.D.base.action.prod (v i).L.action.toPerm)) :=
  (lifts k h yes).conjColumns

end GI.LogSquared.Wide.Wire.RelativeCascade
end
