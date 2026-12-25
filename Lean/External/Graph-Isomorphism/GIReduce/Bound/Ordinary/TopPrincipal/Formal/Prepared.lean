module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Basis
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Selected
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.PositionRoster

@[expose] public section

/-!
# Preparing a single coordinate for the mixed solver

The original lists enumerate just slots and their natural letters.
Schreier traversal gives the label stabilizer and all transporters.
A tensor basis and the mixed position list are constructed internally.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open Equiv Module GI.Vector.Source.Atoms GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {A : N.Packing N.initial a b} (z : Selection A) [DecidableEq z.family.I]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))
    (C : z.AtomLabel (S.stabilizerOver hk i))
    (xs : List z.family.I) (hxs : ∀ x, x ∈ xs)

def orbitData : SlotOrbit C.split.moving :=
  SlotOrbit.scan C.split.moving (S.labelGens hk i) (S.labelGens_top hk i)
    (C.smallList xs) (C.smallList_full xs hxs)

variable (ls : ∀ j : C.Big, List (C.lettersAt j)) (hls : ∀ j x, x ∈ ls j)
    (L : ∀ j : C.Small, C.GroupAt j)
    {T : Type} (e : z.family.I ⊕ T ≃ D.X)
    (he : ∀ g x, (S.numberedMotion hk i).π g (e (.inl x)) =
      e (.inl (z.motion (S.stabilizerOver hk i) g x)))
    (R : ∀ j, Normalized F (L j).L (S.numberedSlot i (C.split.place e j)))
    (Q : ∀ j, Normalized F (formal (C.labels j) (C.J j)) (S.numberedSlot i (e (.inl j.val))))

def preparedLabel
    (lineChart : ∀ j, S.numberedSlot i (e (.inr j)) ≃ₗ[F] F)
    (hr : ∀ j : C.Small, ∀ g : SlotOrbit.Fix C.split.moving j, ∃ c : Fˣ, ∀ v,
      (S.numberedMotion hk i).move g.val v (C.split.place e j) =
        (c : F) • (R j).act ((L j).read g) (v (C.split.place e j)))
    (hp : SlotSplit.Fixed (S.numberedMotion hk i) C.split e C.labels C.J C.q Q)
    (simple : N.action.Simple) (pos : 0 < N.dimension)
    {h : C.Big → ℕ} (hh : ∀ j, h j ^ 2 ≤ N.action.slotDegree (z.family.U j.val))
    (hb : ∀ j k, 2 ^ (C.labels j k).card ≤ h j ^ 32) :
    LabelModel A (S.family.actionOver hk i) := by
  let O := S.orbitData z hk i C xs hxs
  exact S.selectedLabel z hk i C O (fun j => L (O.embed j)) e he
    (fun j => R (O.embed j)) Q lineChart (fun j => hr (O.embed j)) hp
    (S.labelGens hk i) (S.labelGens_top hk i) (C.positions xs ls)
    (C.positions_full xs hxs ls hls) (C.positions_nodup xs ls) (S.tensorBasis i)
    simple pos hh hb

end GI.Vector.Coordinates.Decomposition.Scheme
