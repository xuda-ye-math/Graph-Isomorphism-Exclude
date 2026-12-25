module

public import Isomorphism.LogSquared.RelativeRAM.Factor.Preimage

@[expose] public section

/-! # Computing the seed lifts in the original faithful numbering -/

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

theorem bases : PermList Γ (fun i => (Work.seed (p i) (y i)).groupGens.map
    (FactorPlay.Display.input (Work.part (p i) (y i)) (Work.seed (p i) (y i))).act) :=
  Word.congr h.seeded.root (fun i => congrArg (Codec.permutation (p i).x.s).list.put
    (FactorPlay.Display.high (Work.part (p i) (y i)) (Work.seed (p i) (y i))).symm)

theorem images : PermList Γ (fun i => (Work.seed (p i) (y i)).groupGens.map
    ((FactorPlay.Small.target (c i).m).act.comp ((c i).hom (p i) (y i)))) :=
  Word.congr (h.chart c).2 (fun i => congrArg (Codec.permutation (c i).m).list.put
    ((c i).labels (p i) (y i)).symm)

theorem lift (a : ∀ i, Alt (c i).m) (ha : Scan.Table Γ (fun i => (a i).val)) :
    Scan.Table Γ (fun i => (p i).x.D.base.action (((c i).lift (p i) (y i) (a i)).val.val)) := by
  let v := fun i => FactorPlay.Display.input (Work.part (p i) (y i)) (Work.seed (p i) (y i))
  let w := fun i => FactorPlay.Small.target (c i).m
  have ht : Scan.Table Γ (fun i => (w i).act (a i)) :=
    Word.congr ha (fun i => congrArg (Codec.permutation (c i).m).put (FactorPlay.Small.target_act _).symm)
  have u := Atom.General.Paired.lift (Γ := Γ) v w (fun i => (c i).hom (p i) (y i))
    (fun i => (Work.seed (p i) (y i)).groupGens) a h.size (h.chart c).1 h.bases (h.images c) ht
  apply Word.congr u
  intro i
  exact congrArg (Codec.permutation (p i).x.s).put
    (DFunLike.congr_fun (FactorPlay.Display.act (Work.part (p i) (y i)) (Work.seed (p i) (y i)))
      ((c i).lift (p i) (y i) (a i)))

end Data

end GI.LogSquared.Wide.Wire.RelativeFactorPlay
end
