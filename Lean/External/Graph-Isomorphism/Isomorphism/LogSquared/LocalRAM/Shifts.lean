module

public import Isomorphism.LogSquared.LocalRAM.InitialCalls
public import Isomorphism.First.Quartic.Ordinary.RowTwin.Data

@[expose] public section

/-! # Reading the two offsets on the retained and full alphabets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables
open GI.RAM.Quartic.Focus

namespace Visible

variable (v : Visible Γ x)
include v

variable (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))

include main scale

theorem directory : Thin.Directory Γ (fun i => (x i).u.F) false := by
  let n := fun i => (x i).u.F.markCount false
  have w := v.weaken (e := @Sigma.fst α (fun i => Fin (n i))) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩
  apply Thin.Directory.build (v.sizes main scale false).markCount
  refine w.keep main (scale.liftFin n) Tag.tagIndex false
    (fun z => ((x z.1).u.F.markNumber false).symm z.2) ?_
  simp only [Equiv.apply_symm_apply]
  exact Num.finIndex Γ n

theorem movedOffset (b : Bool) :
    Scan.Table Γ (fun i => (x i).u.F.numberedMarks b
      (((x i).u.stage b).offset (x i).w).val.val) :=
  Symbols.marks v.screen.data (fun i => (v.screen.valid i).2) heightOperations main scale
    (fun i => (((x i).u.stage b).offset (x i).w).val.val) (v.source b).offset b

theorem shortOffset :
    Scan.Table Γ (fun i => (Wide.Rows.shift (x i).lo (x i).w)⁻¹) := by
  have dir := v.directory main scale
  apply Scan.Table.inv _ dir.length
  have acted := dir.action (fun i => ((x i).lo.offset (x i).w).val.val)
    (v.movedOffset main scale false)
  exact Word.congr acted (fun i => congrArg (Codec.permutation _).put
    (Thin.projected false ((x i).lo.source (x i).w) ((x i).lo.offset (x i).w).val))

theorem longOffset :
    Scan.Table Γ (fun i => ((x i).hi.offsetAction (x i).w)⁻¹) := by
  apply Scan.Table.inv _ (v.sizes main scale true).markCount
  exact Word.congr (v.movedOffset main scale true) (fun i => congrArg (Codec.permutation _).put
    (projected_marks ((x i).hi.source (x i).w) true ((x i).hi.offset (x i).w).val))

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
