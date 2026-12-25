module

public import Isomorphism.LogSquared.LocalRAM.FilteredAction

@[expose] public section

/-!
# All columns of the early panel from its retention bits
-/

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

namespace Visible

variable (v : Visible Γ x)
include v

variable (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))

include main scale

theorem shortened (b : Bool)
    (dir : Thin.Directory Γ (fun i => (x i).u.F) b) :
    PermList Γ (fun i => ((x i).original b).source.roots.map
      (Marks.projection b ((x i).original b).source).points) := by
  let z := fun i => (x i).original b
  let l := fun i => (z i).source.roots
  let n := fun i => (l i).length
  have h := v.source b
  have hv := v.weaken (e := @Sigma.fst α (fun i => Fin (n i))) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩
  have g := Atom.Probe.entries (l := l) (f := fun i => (z i).act) h.roots h.degree
  have moved := Symbols.marks hv.screen.data (fun j => (hv.screen.valid j).2)
    heightOperations main (scale.liftFin n) (fun j => ((l j.1).get j.2).val) g b
  have proj := (dir.weaken (e := @Sigma.fst α (fun i => Fin (n i))) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩).action (fun j => ((l j.1).get j.2).val) moved
  exact Atom.Probe.mapTables (l := l) (n := fun i => Marks.count (x i).u.F b)
    (fun i => (Marks.projection b (z i).source).points)
    (Atom.Probe.count (l := l) (f := fun i => (z i).act) h.roots)
    (Word.congr proj (fun j => congrArg (Codec.permutation _).put
      (Thin.projected b (z j.1).source ((l j.1).get j.2))))

theorem small (dir : Thin.Directory Γ (fun i => (x i).u.F) false) :
    Panel.Known Γ (fun i => (x i).small) := by
  have h := v.source false
  have t := v.screen.top
  refine ⟨h.parameter,h.degree,t.degree,v.rows false,dir.length,
    h.roots,h.topRoots t,h.numbered t,v.shortened main scale false dir,?_,?_⟩
  · intro β Δ e inc k hk
    have w := v.weaken inc
    have raw := (dir.weaken inc).full k hk
    have key := (w.sizes main (scale.weaken inc) false).parent
      (fun i => Thin.original (x (e i)).u.F false (k i)) raw
    unfold Thin.original at key
    simp only [Equiv.symm_apply_apply] at key
    exact (w.orbits false).parent
      (fun i => (x (e i)).u.F.positionNumber false
        (((Marks.index (x (e i)).u.F false).symm (k i)).val.1)) key
  intro β Δ e inc q hq
  exact (v.weaken inc).row false q hq

theorem shortBasis (mask : Num (Γ.bindFin (fun i => (x i).u.F.markCount false))
    (fun z => bit (Thin.kept (x z.1).u.F false z.2))) : Row.ShortBasis Γ x :=
  v.short (v.small main scale (Thin.Directory.build (v.sizes main scale false).markCount mask))

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
