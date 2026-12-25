module

public import Isomorphism.LogSquared.FrameRAM.CascadeDualControl
public import Isomorphism.LogSquared.FrameRAM.CascadeCurrent

@[expose] public section

/-! # Preserve the original matrix chart at every strict residual question -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
open GI.LogSquared.Positions GI.RAM.Auxiliary.SingleExponential
attribute [local instance] Node.restrict Node.tower Node.coeffAlg Node.coeffTower Node.oppTower Node.eqH

open DualAxis FrameTree FrameTree.Levels
namespace Dual
open GI.Service Support
variable {g : α → Control} {f : α → Policy}
  {a : α → Node} {j : ∀ i, Trail (g i).root.a (a i)} {p : ∀ i, (a i).Model}

variable (c : ∀ i, GeneratorCoset (a i).H)
    (K : ∀ i, Subgroup ((a i).ambient (c i))) (s : ∀ i, Seeds (K i))

theorem residual (u : Prepared Γ (roots g) a j p)
    (d : Data Γ (fun i => (a i).tailNode (c i) (K i) (s i))) :
    Prepared Γ (roots g) (fun i => (a i).tailNode (c i) (K i) (s i))
      (fun i => (j i).residual (c i) (K i) (s i))
      (fun i => (p i).tail (c i) (K i) (s i)) := by
  let b := fun i => (a i).tailNode (c i) (K i) (s i)
  let t := fun i => (j i).residual (c i) (K i) (s i)
  let q := fun i => (p i).tail (c i) (K i) (s i)
  have v : Trail.Indexed Γ (fun i => (g i).root.L) t := ⟨u.root.base,u.indexed.mask⟩
  have ok : ∀ i, (t i).Aligned (g i).root.L.model (q i) := fun i => (u.fits i).aligned
  refine ⟨u.root,v,v.restricted (p := q) ok d,u.ring,?_,u.pos⟩
  intro i
  have z := (u.fits i).bounded
  have w := u.root.narrow i _ _ (u.fits i).ok ((a i).tailProfile (c i) (K i) (s i))
  exact ⟨ok i,⟨z.floor,z.labels,z.prime,z.height,z.coeff⟩,w,(u.fits i).history.tail _ _ _⟩
end Dual
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
