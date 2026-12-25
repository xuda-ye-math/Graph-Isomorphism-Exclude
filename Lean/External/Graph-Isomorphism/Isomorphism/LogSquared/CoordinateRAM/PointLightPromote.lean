module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightSlots

@[expose] public section

/-! # Rebuild the position block from the permutation on the original lifted points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

abbrev outer := Ordered.outer c.node.A.action c.node.R.positionsDomain

theorem commutes (g : c.node.A.ambient) (j : Fin c.node.degree) :
    c.a.visibleOuter (c.a.D.lifted.included c.cut.field g) (c.embed j) =
      c.embed (c.outer g j) := by
  apply (Ordered.slot c.a.places).injective
  unfold visibleOuter outer
  erw [Ordered.outer_apply,c.slot,c.slot,Ordered.outer_apply]
  exact (inflate_in g.val _).1

variable (h : Lengths Γ (fun i => (q i).a)) (s : Slots Γ (fun i => (q i).embed))
include h s

theorem promote (g : ∀ i, (q i).node.A.ambient)
    (hg : Scan.Table Γ (fun i => (q i).cut.keptAct (g i))) :
    Scan.Table Γ (fun i => (q i).root.amb (g i)) := by
  have p := h.outerTable (fun i => (q i).a.D.lifted.included (q i).cut.field (g i)) hg
  have d := s.restrict (q := fun i => (q i).outer (g i)) p
    (fun i => (q i).commutes (g i))
  have f : Scan.Table Γ (fun i => (q i).root.tail (g i)) :=
    Word.congr hg fun i => congrArg (Codec.permutation _).put
      (DFunLike.congr_fun (q i).tail_eq (g i)).symm
  exact block_table s.count h.total d f

theorem promotedAmbient : Convert Γ (fun i => (q i).cut.keptAct) (fun i => (q i).root.amb) := by
  refine ⟨h.total,?_⟩
  intro β Δ e k he
  exact promote (q := q ∘ e) (h.pull ⟨k,he⟩) (s.pull e k he)

theorem promotedActual : Convert Γ (fun i => (q i).cut.lightAct) (fun i => (q i).root.act) := by
  refine ⟨h.total,?_⟩
  intro β Δ e k he g hg
  apply promote (q := q ∘ e) (h.pull ⟨k,he⟩) (s.pull e k he)
    (fun i => (q (e i)).node.η (g i))
  exact Word.congr hg fun i => congrArg (Codec.permutation _).put
    (DFunLike.congr_fun (q (e i)).cut.compatible (g i)).symm

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
