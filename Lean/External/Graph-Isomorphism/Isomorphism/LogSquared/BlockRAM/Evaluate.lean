module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.LogSquared.BlockRAM.Scene
public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Recovering arbitrary generator actions from the packet

The auxiliary vector problem is viewed as an affine task with zero
translation. This lets the existing evaluation algorithm lift any
cover permutation to the action matrices on the recorded generators.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic.Elimination GI.FiniteAlgebra
open GI.RAM.First.Quartic.Inflation

namespace Presentation

variable {α β : Type} {Γ : Formula.Context α} {q : α → Jobs.Transport.Query}
    (h : Jobs.Transport.Data Γ q)

def zero (t : Jobs.Transport.Query) : GI.Vector.Affine.Job t.N where
  f := fun _ => 0
  cocycle _ _ := by rw [map_zero,add_zero]
  target := t.y

include h

theorem width : Num Γ (fun a => (q a).N.coords.tests.length) :=
  GI.RAM.Quartic.Elimination.width (p := fun i => (q i).p) (V := fun i => (q i).N.V)
    (cs := fun i => (q i).N.coords.tests) (x := fun i => (q i).x) h.source

theorem basis : Word Γ (fun a => GI.RAM.Quartic.Elimination.rows (q a).N.coords.tests (q a).N.coords.gens) :=
  h.basis

theorem offsets : Word Γ (fun a => GI.RAM.Quartic.Elimination.rows (q a).N.coords.tests
    ((q a).N.gens.map (zero (q a)).f)) := by
  let n := fun i => (q i).N.gens.length
  apply map_rows (p := fun i => (q i).p) (V := fun i => (q i).N.V)
    (l := fun i => (q i).N.gens) (cs := fun i => (q i).N.coords.tests)
    (fun i => (zero (q i)).f) h.count
  exact zero_row (Γ := Γ.bindFin n) (p := fun z => (q z.1).p)
    (V := fun z => (q z.1).N.V) (fun z => (q z.1).N.coords.tests) ((width h).liftFin n)

theorem affine : Affine.Data Γ (M := fun i => (q i).N)
    (fun i => cover (q i).N) (fun i => zero (q i)) := by
  refine ⟨h.prime,h.degree,width h,h.columns.gens,basis h,offsets h,?_,h.target⟩
  apply h.columns.actions.congr
  intro i
  simp only [Jobs.Transport.Query.matrices,
    Affine.matrices,Affine.images,List.map_map]
  rfl

theorem matrix (g : ∀ a, (q a).N.G) (hg : Scan.Table Γ (fun a => cover (q a).N (g a))) :
    Word Γ (fun a => GI.RAM.Quartic.Elimination.rows (q a).N.coords.tests
      ((q a).N.coords.gens.map ((q a).N.action.act (g a)))) :=
  ((affine h).evaluate (fun a => (q a).N.numberedDomain.faithful) g hg).1

theorem hom {m : α → ℕ} (θ : ∀ a, (q a).N.G →* Perm (m a))
    (hm : Num Γ m) (hθ : PermList Γ (fun a => (q a).N.gens.map (θ a)))
    (g : ∀ a, (q a).N.G) (hg : Scan.Table Γ (fun a => cover (q a).N (g a))) :
    Scan.Table Γ (fun a => θ a (g a)) := by
  have hl := Atom.Lift.transfer (fun a => cover (q a).N) θ
    (fun a => (q a).N.numberedDomain.faithful) (fun a => (q a).N.gens)
    (fun a => [g a]) (fun a => (q a).N.generated) h.degree hm h.columns.gens hθ
    ((PermList.empty _).cons hg)
  exact hl.get hm (i := fun _ => ⟨0,by simp⟩) (Num.const _ 0)

end Presentation

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideSplit
end
