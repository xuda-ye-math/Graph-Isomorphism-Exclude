module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Checks
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalSource

@[expose] public section

/-!
# A selected coordinate supplies a mixed label model

The moving group at one representative per orbit determines all
small positions. The actual local images, their lists and the
injection into the original slots come from that choice. Only the
fixed-slot representations, their projective comparisons and the
original per-slot dimension estimates enter as mathematical data.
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
    (O : SlotOrbit C.split.moving) (L : ∀ j : O.Rep, C.GroupAt (O.embed j))
    {T : Type} (e : z.family.I ⊕ T ≃ D.X)
    (he : ∀ g x, (S.numberedMotion hk i).π g (e (.inl x)) =
      e (.inl (z.motion (S.stabilizerOver hk i) g x)))
    (R : ∀ j, Normalized F (L j).L (S.numberedSlot i (C.split.place e (O.embed j))))
    (Q : ∀ j, Normalized F (formal (C.labels j) (C.J j)) (S.numberedSlot i (e (.inl j.val))))

abbrev selectedPositions := C.Small ⊕ (Σ b, LetterType C.labels b)

def selectedLabel
    (lineChart : ∀ j, S.numberedSlot i (e (.inr j)) ≃ₗ[F] F)
    (hr : SlotOrbit.Stationary (S.numberedMotion hk i) O (C.split.place e)
      (fun j => (L j).read) R)
    (hp : SlotSplit.Fixed (S.numberedMotion hk i) C.split e C.labels C.J C.q Q)
    (s : List (S.stabilizerOver hk i)) (hs : listGroup s = ⊤)
    (positions : List (S.selectedPositions z hk i C)) (ht : ∀ x, x ∈ positions)
    (hu : positions.Nodup) {n : ℕ} (basis : Basis (Fin n) F (S.family.W (S.family.numbering i)))
    (simple : N.action.Simple) (pos : 0 < N.dimension)
    {h : C.Big → ℕ} (hh : ∀ j, h j ^ 2 ≤ N.action.slotDegree (z.family.U j.val))
    (hb : ∀ j k, 2 ^ (C.labels j k).card ≤ h j ^ 32) :
    LabelModel A (S.family.actionOver hk i) := by
  let H := fun j => (L j).L
  let groups := LocalProduct.groups H
  let r := fun j => (LocalProduct.iso H j).toMonoidHom.comp (L j).read
  let R' := LocalProduct.action H R
  let T' := S.markedTensor hk i C.split O e he C.labels C.J C.hJ groups R' Q
  let checks := S.markedChecks hk i C.split O e he C.labels C.J C.q C.hJ groups r R' Q
    lineChart hr.product hp
  let localList := fun j => (L j).roster
  exact S.mixedLabel z hk i C.labels C.J C.hJ C.f C.u (O.table C.labels groups)
    (O.shift C.labels groups r) T' checks s hs positions ht hu
    (LocalProduct.localList H localList) (LocalProduct.localList_full H localList
      (fun j => (L j).full)) (fun x => C.localProduct_size O L (O.kind x)) basis
    C.smallSlot (C.localProduct_source O L) C.count C.large_test hb
    (z.dimensions C.bigSlot simple pos hh)

end GI.Vector.Coordinates.Decomposition.Scheme
