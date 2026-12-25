module

public import Isomorphism.LogSquared.CoordinateRAM.PointRetainedImages

@[expose] public section

/-! # Preserve both indices under the projection to the full slot representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


variable (a : Whole C c main O)

abbrev primary := O.embed (O.kind a.val)

theorem plain_images :
    (localValues R c main O (.inr a)).map (forgetLocal O (primary c main O a)) =
      (factorRows c main (primary c main O a)).map MulAut.conj := by
  have hk := (kept_stable C a.val c main O (O.transport a.val)).mpr a.property
  rw [O.kind_target] at hk
  have h := placed_eq c main O _ hk (congrArg O.embed (O.kind_embed _))
  dsimp only [localValues, localChart, Native.Row.blockPick, Native.Row.wholePick, placed,
    primary, Native.Row.Local, Sum.elim, Native.Row.WholeGroup, localKind, localLimit] at h ⊢
  with_reducible_and_instances exact h

theorem plain_count : (localValues R c main O (.inr a)).length =
    (factorRows c main (primary c main O a)).length := by
  have len {U V W : Type} (s : List U) (t : List V) (f : U → W) (g : V → W)
      (h : s.map f = t.map g) : s.length = t.length :=
    (List.length_map f).symm.trans ((congrArg List.length h).trans (List.length_map _))
  with_reducible_and_instances exact len _ _ _ _ (plain_images R c main O a)

def plainRank (k : Fin (localValues R c main O (.inr a)).length) :
    Fin (factorRows c main (primary c main O a)).length :=
  k.cast (plain_count R c main O a)

theorem rankedPair {U V W : Type} (s : List U) (t : List V)
    (f : U → W) (g : V → W) (h : s.map f = t.map g) (i : Fin s.length)
    (l : s.length = t.length) : f (s.get i) = g (t.get (i.cast l)) := by
  obtain ⟨j,hj,e⟩ := mapped_rank s t f g h i
  have eq : j = i.cast l := Fin.ext hj
  rw [← eq]
  exact e

theorem plain_projection (k : Fin (localValues R c main O (.inr a)).length) :
    forgetLocal O (primary c main O a) ((localValues R c main O (.inr a)).get k) =
      MulAut.conj ((factorRows c main (primary c main O a)).get (plainRank R c main O a k)) := by
  unfold plainRank
  with_reducible_and_instances
    exact rankedPair _ _ _ _ (plain_images R c main O a) k (plain_count R c main O a)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
