module

public import Isomorphism.LogSquared.CoordinateRAM.PointOutput
public import Isomorphism.LogSquared.CoordinateRAM.PointChosen

@[expose] public section

/-! # Record the chart transport equalities before specializing to a job -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed

structure PortFacts (x : PointBoard) (p : AtlasPort) {m : ℕ}
    (s : List (Perm m)) (b r : Bits) : Prop where
  count : x.s.length = s.length
  original : p.m = m
  projected : p.n = x.degree
  start : (Codec.permutation p.m).list.put p.start = (Codec.permutation m).list.put s
  across : (Codec.permutation p.n).list.put p.across =
    (Codec.permutation x.degree).list.put x.moves
  result : p.projected = b
  finish : p.output = r

theorem PortFacts.read {x : α → PointBoard} {p : α → AtlasPort} {m : α → ℕ}
    {s : ∀ i, List (Perm (m i))} {b r : α → Bits}
    (facts : ∀ i, PortFacts (x i) (p i) (s i) (b i) (r i))
    (hm : Num Γ m) (hs : PermList Γ s) (h : PointBoard.LocalTests Γ x)
    (hb : Word Γ b) : Word Γ r :=
  PointBoard.restore p s b r hm hs h.probes.tests hb (fun i => (facts i).count)
    (fun i => (facts i).original) (fun i => (facts i).projected)
    (fun i => (facts i).start) (fun i => (facts i).across)
    (fun i => (facts i).result) (fun i => (facts i).finish)

def BranchFacts (x : PositionTape.Branch) (p : AtlasPort) {m : ℕ}
    (s : List (Perm m)) (b r : Bits) : Prop := PortFacts x.board p s b r

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (a : (joined C c main).I)
    [Fintype (Whole C c main (orbits C))] {n : ℕ}
    (hs : slotProduct C ^ LocalBudget.exponent ≤ n ^ sourcePower)
    (t q : ℕ) (B : PreSource.Requests C c main hs t q)
    (x : (joined C c main).W a × (joined C c main).W a)

open Native.PreSource


variable {m : ℕ} (u : N.G →* Perm m) (view : Affine.Descent.View N u)

include view in
theorem portFacts :
    BranchFacts (chosenBranch C c main a hs) (returnPort C c main a hs t q B x)
      (sourceMoves C c main a (n := n) u) (atlasReply C c main a hs t q B x)
      (lineOutput C c main a hs t q B x u) := by
  rw [BranchFacts,chosen_board]
  exact ⟨source_count C c main a hs u,view.size,rfl,
    source_encoding C c main a hs t q B x u view,
    moves_encoding C c main a hs t q B x,return_reply C c main a hs t q B x,
    output_eq C c main a hs t q B x u view⟩

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
