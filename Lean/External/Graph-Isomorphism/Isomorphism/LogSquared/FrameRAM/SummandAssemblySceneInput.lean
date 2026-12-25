module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRequest
public import GIReduce.LogSquared.Positions.TreePassiveRoundCosets

@[expose] public section

/-! # Use the original action and the exact translated target on the bridge -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree
namespace Assembly
attribute [local instance] jointDefect_normal
namespace Scene
open GI.Position.Batches.Mixed
variable (d : Scene)

theorem primary : IsPGroup d.route.p d.route.forth.ker :=
  (d.a.s.surjections d.a.main d.a.c d.a.cp).2.2

abbrev target (t : d.src.H) := Covered.target (v := d.src) d.a.s.group t
abbrev comparison := bridgeTask d.src.v d.a.s.group d.a.s.reduce d.a.product

def start (t : d.src.H) : Request where
  w := d.route
  d := d.src.v.d
  j := {
    H := d.a.B
    incl := MonoidHom.id _
    injective := Function.injective_id
    seeds := d.a.basis
    F := d.src.F
    base := d.src.v.q.base
    V := d.src.V
    C := d.src.C
    task := d.comparison
    x := d.src.left
    y := (d.src.v.q.task.move t 1).symm d.src.right
    size := d.src.v.q.size
    restore := fun _ => () }
  bases := ⟨d.src.B.e,d.src.B.m,d.src.B.n,d.src.B.field,d.src.B.coeff,d.src.B.space⟩

theorem atStart (t : d.src.H) :
    (d.start t).before.solutions = d.a.back ⁻¹' d.target t := by
  ext g
  exact (Batch.shifted d.src.v.q.task d.src.left d.src.right t 1 (d.a.back g).val).symm

theorem project (t : d.src.H) (z : Option (GeneratorCoset (d.start t).before.H))
    (hz : answers z = (d.start t).before.solutions) :
    answers (d.a.descend z) = d.target t :=
  d.a.descend_exact z (hz.trans (d.atStart t))
end Scene
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
