module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectFactor
public import GIReduce.LogSquared.Positions.TreeDualDetectRecognition

@[expose] public section

/-! # Multiplying in a simple quotient by its first lifts -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect
variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}

namespace Space
variable (q : Space) {p r : ℕ} (k : High q.G p r) (j : k.I)

def simple : ModelPlay.Presentation :=
  ⟨k.T j,inferInstance,Classical.typeDecidableEq _,(q.factorTable k j).after⟩

theorem simple_rank (x : k.T j) :
    ((q.simple k j).rank x).val = Roster.rank (q.factorTable k j).after x := by
  have e : (q.simple k j).rank.symm (Roster.position (q.factorTable k j).after x) = x :=
    Roster.retrieve _ _
  exact congrArg Fin.val ((congrArg (q.simple k j).rank e.symm).trans
    ((q.simple k j).rank.apply_symm_apply _))

theorem lift_mul (x y : k.T j) :
    (q.factorTable k j).send ((q.factorTable k j).rep x * (q.factorTable k j).rep y) = x*y :=
  (map_mul (Detect.factor k j) _ _).trans (congrArg₂ (· * ·)
    ((q.factorTable k j).right x) ((q.factorTable k j).right y))

end Space

theorem Paired.simpleMul (d : Paired Γ f) (hr : Num Γ r)
    {j : ∀ i, (k i).I} (hj : Num Γ (fun i =>
      Roster.rank ((a i).positions (k i)).after (j i)))
    (x y : ∀ i, (k i).T (j i))
    (hx : Num Γ (fun i => (((a i).simple (k i) (j i)).rank (x i)).val))
    (hy : Num Γ (fun i => (((a i).simple (k i) (j i)).rank (y i)).val)) :
    Num Γ (fun i => (((a i).simple (k i) (j i)).rank (x i * y i)).val) := by
  let b := fun i => (a i).cut (k i).E
  let q := fun i => (a i).factorTable (k i) (j i)
  have m := ((d.high hr k).cut d).toRead
  have w := d.factorTable hr hj
  have r : Label Γ (a := b) (fun i => (q i).rep (x i)) :=
    w.ascend x (hx.congr fun i => (a i).simple_rank (k i) (j i) (x i))
  have s : Label Γ (a := b) (fun i => (q i).rep (y i)) :=
    w.ascend y (hy.congr fun i => (a i).simple_rank (k i) (j i) (y i))
  apply (w.descend _ (m.mul r s)).congr
  intro i
  exact (congrArg (Roster.rank (q i).after) ((a i).lift_mul (k i) (j i) _ _)).trans
    ((a i).simple_rank (k i) (j i) _).symm
end Local

end Node

end GI.LogSquared.FrameRAM
end
