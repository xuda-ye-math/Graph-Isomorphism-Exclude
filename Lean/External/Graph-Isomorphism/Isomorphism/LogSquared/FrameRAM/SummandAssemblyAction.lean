module

public import Isomorphism.LogSquared.FrameRAM.SummandAssemblyRows
public import GIReduce.LogSquared.Positions.TreePassiveRoundNewLabels
public import GIMachine.First.Lift.Action

@[expose] public section

/-! # Keep the original action alongside the regular labels of the product -/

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
open GI.Service
attribute [local instance] jointDefect_normal
variable (a : Assembly)

theorem injective : Function.Injective a.s.act :=
  a.s.v.faithful.comp a.s.group.subtype_injective

abbrev radial := a.s.act.comp a.s.π.ker.subtype

def tail : Domain a.s.π.ker (Fin a.N) :=
  (Pullback.numbered a.radial (a.injective.comp a.s.π.ker.subtype_injective)).D

theorem tail_action : a.tail.ρ.toPerm = a.radial := RightAction.toPerm_ofPerm _

abbrev marks := newLabels a.tail (fun j => ↥(a.T j))
abbrev regular : a.G →* Perm a.order.degree := a.order.action.comp a.marks

theorem faithfulOrder {I Y R : Type} {T : I → Type} [∀ j, Group (T j)] [Group R]
    (v : RegularOrder T Y) (D : Domain R Y) :
    Function.Injective (v.action.comp (newLabels D T)) :=
  v.faithful.comp (newLabels_injective (T := T) D)

theorem regular_inj : Function.Injective a.regular := faithfulOrder a.order a.tail

abbrev degree := a.N + a.order.degree

def joined : (a.s.group × a.G) →* Perm a.degree :=
  (First.Lift.block a.N a.order.degree).comp (a.s.act.prodMap a.regular)

theorem separate {p x : ℕ} : Function.Injective (First.Lift.block p x) := by
  intro g h e
  apply Prod.ext
  · apply Equiv.ext
    intro i
    have k := Equiv.congr_fun e (Fin.castAdd x i)
    rw [First.Lift.left,First.Lift.left] at k
    exact Fin.ext (congrArg (@Fin.val (p+x)) k)
  apply Equiv.ext
  intro i
  have k := Equiv.congr_fun e (Fin.natAdd p i)
  rw [First.Lift.right,First.Lift.right] at k
  exact Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (p+x)) k))

theorem double {G H : Type} [Group G] [Group H] {n m : ℕ}
    (p : G →* Perm n) (q : H →* Perm m) (hp : Function.Injective p) (hq : Function.Injective q) :
    Function.Injective ((First.Lift.block n m).comp (p.prodMap q)) := by
  intro x y h
  have e : (p.prodMap q) x = (p.prodMap q) y := separate h
  exact Prod.ext (hp (congrArg Prod.fst e)) (hq (congrArg Prod.snd e))

theorem joined_injective : Function.Injective a.joined :=
  double a.s.act a.regular a.injective a.regular_inj

abbrev act := a.joined.comp a.B.subtype
theorem faithful : Function.Injective a.act := by
  intro x y h
  exact a.B.subtype_injective (a.joined_injective h)
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
