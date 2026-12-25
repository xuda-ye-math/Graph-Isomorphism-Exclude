module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Masks

@[expose] public section

/-! # Evaluating the chart on a lifted element using its generator graph -/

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

open GI.RAM.First.Quartic GI.RAM.ShortRead
open GI.Graph.FirstPlans.Frame.Layers (columns header)
open GI.Abelian.Realize GI.Height.Compute GI.Tables.Label.Decode
variable {p : α → Problem} {main : GI.CFSG} {r : Rates}
    {y : ∀ i, Request (p i)}

namespace Data
variable (h : Data Γ p y)
include h

variable (c : ∀ i, Work.Chart (p i) (y i))

theorem evaluate (g : ∀ i, (Work.seed (p i) (y i)).K)
    (hg : Scan.Table Γ (fun i => (p i).x.D.base.action (g i).val.val)) :
    Scan.Table Γ (fun i => ((c i).hom (p i) (y i) (g i)).val) := by
  let w := fun i => Work.seed (p i) (y i)
  let v := fun i => FactorPlay.Display.input (Work.part (p i) (y i)) (w i)
  let b := fun i => (FactorPlay.Small.target (c i).m).act.comp ((c i).hom (p i) (y i))
  have a : Scan.Table Γ (fun i => (v i).act (g i)) :=
    Word.congr hg (fun i => congrArg (Codec.permutation (p i).x.s).put
      (DFunLike.congr_fun (FactorPlay.Display.act (Work.part (p i) (y i)) (w i)) (g i)).symm)
  have l := Atom.Lift.transfer (Γ := Γ) (G := fun i => ↥(w i).K) (fun i => (v i).act) b
    (fun i => (v i).faithful) (fun i => (w i).groupGens) (fun i => [g i])
    (fun i => inside_generates _ _ (w i).generated) h.size (h.chart c).1 h.bases (h.images c)
    ((PermList.empty _).cons a)
  apply Word.congr (l.get (h.chart c).1 (i := fun _ => ⟨0,by simp⟩) (Num.const Γ 0))
  intro i
  exact congrArg (Codec.permutation (c i).m).put
    (FactorPlay.Small.target_act ((c i).hom (p i) (y i) (g i)))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
