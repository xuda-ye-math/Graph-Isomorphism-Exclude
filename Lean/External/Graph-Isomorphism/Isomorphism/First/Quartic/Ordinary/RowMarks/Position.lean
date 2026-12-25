module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Move

@[expose] public section

/-!
# The complete action on numbered positions

For each source number compute the unique target that passes the
kernel test. Tabulation of the resulting numbers is the permutation
in the frame's specified order.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary

theorem position_iff {d : ℕ} {j : Internal d} (F : Frame j) (b : Bool) (g : j.cover.group)
    (u v : Fin (F.positionCount b)) :
    F.axisMove g (((F.positionNumber b).symm u).val) = ((F.positionNumber b).symm v).val ↔
      v = F.numberedPositions b g u := by
  obtain ⟨a,rfl⟩ := (F.positionNumber b).surjective u
  obtain ⟨z,rfl⟩ := (F.positionNumber b).surjective v
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,F.numberedPositions_apply,
    (F.positionNumber b).injective.eq_iff,eq_comm (a := z)]
  exact ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)
    (g : ∀ i, (x i).j.cover.group) (hg : Scan.Table Γ (fun i => (g i).val))
    (b : Bool)

include h hp o hg

theorem position_test (u v : ∀ i, Fin ((x i).F.positionCount b))
    (hu : Num Γ (fun i => (u i).val)) (hv : Num Γ (fun i => (v i).val)) :
    Num Γ (fun i => bit (v i = (x i).F.numberedPositions b (g i) (u i))) := by
  have e := axes h hp o b
  exact (test_move h hp o g hg
    (fun i => (((x i).F.positionNumber b).symm (u i)).val) (e.slot u hu) (e.part u hu)
    (fun i => (((x i).F.positionNumber b).symm (v i)).val) (e.slot v hv) (e.part v hv)).congr
    (fun i => congrArg bit (propext (position_iff (x i).F b (g i) (u i) (v i))))

theorem position_at (u : ∀ i, Fin ((x i).F.positionCount b))
    (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => ((x i).F.numberedPositions b (g i) (u i)).val) := by
  let n := fun i => (x i).F.positionCount b
  exact locate (count h hp o b) _
    (position_test (lift_given h n) (fun z => hp z.1) o (fun z => g z.1) (hg.liftFin n) b
      (fun z => u z.1) Sigma.snd (hu.liftFin n) (Num.finIndex Γ n))

theorem positions : Scan.Table Γ (fun i => (x i).F.numberedPositions b (g i)) := by
  let n := fun i => (x i).F.positionCount b
  exact Scan.table (count h hp o b)
    (position_at (lift_given h n) (fun z => hp z.1) o (fun z => g z.1) (hg.liftFin n) b
      Sigma.snd (Num.finIndex Γ n))

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
