module

public import Isomorphism.LogSquared.LocalRAM.FullMarks

@[expose] public section

/-!
# Building the late panel from the frame and the ordered pair

All queries about rows descend through the kernel orbit system.
The full alphabet is used only in the late panel and as temporary
data for filtering the early one.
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

theorem sizes (b : Bool) :
    RowMarks.Sizes Γ (fun i => (x i).u.F) b :=
  Symbols.sizes v.screen.data (fun i => (v.screen.valid i).2) heightOperations main scale b

theorem generators (b : Bool) :
    PermList Γ (fun i => ((x i).original b).source.roots.map
      (((x i).original b).source.projection b).points) := by
  let z := fun i => (x i).original b
  let l := fun i => (z i).source.roots
  let n := fun i => (l i).length
  have h := v.source b
  have hv := v.weaken (e := @Sigma.fst α (fun i => Fin (n i))) (Δ := Γ.bindFin n)
    ⟨some,fun _ _ => rfl⟩
  have g := Atom.Probe.entries (l := l) (f := fun i => (z i).act) h.roots h.degree
  have moved := Symbols.marks hv.screen.data (fun j => (hv.screen.valid j).2)
    heightOperations main (scale.liftFin n) (fun j => ((l j.1).get j.2).val) g b
  exact Atom.Probe.mapTables (l := l) (n := fun i => (x i).u.F.markCount b)
    (fun i => ((z i).source.projection b).points)
    (Atom.Probe.count (l := l) (f := fun i => (z i).act) h.roots)
    (Word.congr moved (fun j => congrArg (Codec.permutation _).put
      (projected_marks (z j.1).source b ((l j.1).get j.2))))

theorem large : Panel.Known Γ (fun i => (x i).large) := by
  have h := v.source true
  have t := v.screen.top
  refine ⟨h.parameter,h.degree,t.degree,v.rows true,(v.sizes main scale true).markCount,
    h.roots,h.topRoots t,h.numbered t,v.generators main scale true,?_,?_⟩
  · intro β Δ e inc k hk
    have w := v.weaken inc
    exact (w.orbits true).parent
      (fun i => (x (e i)).u.F.positionNumber true
        (((x (e i)).u.F.markNumber true).symm (k i)).1)
      ((w.sizes main (scale.weaken inc) true).parent k hk)
  intro β Δ e inc q hq
  exact (v.weaken inc).row true q hq

theorem longBasis : Row.LongBasis Γ x := v.long (v.large main scale)

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
