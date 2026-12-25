module

public import Isomorphism.LogSquared.RelativeRAM.Coset.Inner

@[expose] public section

/-! # Project a leaf representative to its original row and encode the leaf action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCosetPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters

theorem projection (t : Tag) (j : (leaf t).row) :
    t.blank.π.parent j = embed t ((leaf t).rep j) t.S.point := by
  have e : t.blank.π.parent ((leaf t).label ((leaf t).rep j)) =
      t.blank.P.row.act t.blank.P.point ((leaf t).rep j)⁻¹ :=
    Star.toRows_point _ _ _ _ _ _ _ _
  rw [(leaf t).read] at e
  rw [e]
  change (embed t ((leaf t).rep j)⁻¹)⁻¹ t.S.point = _
  rw [map_inv,inv_inv]

variable {t : α → Tag}

theorem parent (h : Readable Γ (fun i => leaf (t i)))
    (point : Num Γ (fun i => (t i).S.point.val)) :
    LabelScheme.Parents Γ (fun i => (t i).blank.π.parent) := by
  let n := fun i => (leaf (t i)).size
  have w := (h.lift n).rep Sigma.snd (Num.finIndex Γ n)
  apply Focus.vector_word (c := fun _ => Codec.nat)
    (v := fun i j => ((t i).blank.π.parent j).val) h.count
  apply Num.put
  apply (w.apply (j := fun i => (t i.1).S.point) (point.liftFin n)).congr
  exact fun i => congrArg Fin.val (projection _ _).symm

theorem profile (h : TagData Γ t) (s : Screen Γ t)
    (r : Readable Γ (fun i => leaf (t i)))
    (point : Num Γ (fun i => (t i).S.point.val))
    (schedule : Word Γ (fun i => plan (t i).blank.T)) : Profile Γ t := by
  apply build_profile h s
  exact ⟨s.cutoff,r.count,parent r point,r.header_word (fun i => (t i).blank.D.base)
    (fun i => (t i).blank.P.image) h.data.coord.size (inputs h s),schedule⟩

end GI.LogSquared.Wide.Wire.RelativeCosetPlay
end
