module

public import Isomorphism.LogSquared.CoordinateRAM.PointFormal

@[expose] public section

/-! # Match the original chart indices to the lifted list without sorting -/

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


variable (a : R.Light)
abbrev letterRows := Support.lifts (R.sets a.val.val a.property)
  (Native.Row.ambient a.val.val a.property) (R.alphabetGens a) (R.alphabet_top a)

abbrev projectLetter := Atoms.toFormal (R.sets a.val.val a.property)
  (Native.Row.ambient a.val.val a.property)

theorem equalRows :
    localValues R c main O (.inl a) = (letterRows R a).map (projectLetter R a) := by
  rw [letterRows,projectLetter,Support.images]
  change (Atoms.localList (R.sets a.val.val a.property) _ (R.alphabetGens a)
    (R.alphabet_top a)).map id = _
  exact List.map_id _

def lightRank (k : Fin (localValues R c main O (.inl a)).length) :=
  k.cast ((congrArg List.length (equalRows R c main O a)).trans (List.length_map _))

theorem projection (k : Fin (localValues R c main O (.inl a)).length) :
    (localValues R c main O (.inl a)).get k =
      projectLetter R a ((letterRows R a).get (lightRank R c main O a k)) := by
  obtain ⟨l,hl,he⟩ := mapped_rank (localValues R c main O (.inl a)) (letterRows R a)
    id (projectLetter R a) ((List.map_id _).trans (equalRows R c main O a)) k
  have eq : l = lightRank R c main O a k := Fin.ext hl
  rw [← eq]
  exact he

abbrev letterStep (t : R.atBlock c main O (.inl a)) :=
  R.stationary a.val.val a.property (R.lightFix c main O a t)

theorem signed_product (t : R.atBlock c main O (.inl a))
    (k l : Fin (localValues R c main O (.inl a)).length) :
    checks R c main O (.inl a) t k l ↔
      projectLetter R a ((letterRows R a).get (lightRank R c main O a k)) *
        projectLetter R a (letterStep R c main O a t) =
      projectLetter R a ((letterRows R a).get (lightRank R c main O a l)) := by
  dsimp only [checks]
  rw [projection,projection]
  rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
