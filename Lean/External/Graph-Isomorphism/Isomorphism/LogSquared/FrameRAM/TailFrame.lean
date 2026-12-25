module

public import Isomorphism.LogSquared.FrameRAM.TailBinary
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Solver

@[expose] public section

/-! # An affine job retaining the entire kernel of the passive permutation action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding

namespace Tail
variable {S : Type} [Group S] {n m : ℕ} (u : S →* Perm n) (hu : Function.Injective u)
    (ψ : S →* Perm m) (hs : Group.IsSolvable ψ.range)
    (c : GeneratorCoset (S × S))

abbrev basis (m : ℕ) := Pi.basisFun (ZMod 2) (Fin (m*m))
abbrev coords (m : ℕ) := Coordinates.fromBasis (basis m)
abbrev sub := (listGroup c.generators).subtype
abbrev seen := (Wreath.square u).comp (sub c)

def board : Dispatch.Frame 2 (Fin (n+n)) where
  G := listGroup c.generators
  V := space m
  π := RightAction.ofPerm (seen u c)
  faithful := by
    rw [RightAction.toPerm_ofPerm]
    exact (Wreath.square_injective u hu).comp (listGroup c.generators).subtype_injective
  points := List.finRange _
  full := List.mem_finRange
  gens := internal c.generators
  generated := internal_generated _
  action := (matrix ψ).comap (sub c)
  coords := coords m
  solvable := soluble ψ hs c

def frame : Solvable.Frame where
  p := 2
  P := Fin (n+n)
  N := board u hu ψ hs c
  n := n+n
  e := Equiv.refl _
  order := List.map_id _

theorem act_eq : (frame u hu ψ hs c).act = seen u c := by
  change (Equiv.refl _).permCongrHom.toMonoidHom.comp (RightAction.ofPerm (seen u c)).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  exact MonoidHom.ext fun _ => Equiv.ext fun _ => rfl

def delta (g : S × S) := (matrix ψ).act g (flag m) - flag m

def equation : Dispatch.Affine (board u hu ψ hs c) where
  f g := delta ψ g.val
  cocycle := by
    intro g h
    change (matrix ψ).act (g.val * h.val) (flag m) - flag m =
      (matrix ψ).act h.val ((matrix ψ).act g.val (flag m) - flag m) +
      ((matrix ψ).act h.val (flag m) - flag m)
    rw [LinearRight.act_mul,map_sub,sub_add_sub_cancel]
  target := delta ψ c.rep⁻¹

def job : Solvable.Job := ⟨frame u hu ψ hs c,equation u hu ψ hs c⟩

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
