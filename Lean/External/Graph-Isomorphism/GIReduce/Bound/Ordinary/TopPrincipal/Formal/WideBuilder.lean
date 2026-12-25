module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.WideModel

@[expose] public section

/-!
# A coordinate model from independent slot charges

The orbit representatives lie in the small-slot subset. Their local
groups are sections of the corresponding automorphism groups. Carrying
the simple group along a transporter charges each repeated local group
to its own original slot. No choice of packing enters the construction.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Equiv Module GI.Vector.Source.Atoms GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

namespace SlotSplit

variable {H X : Type} [Group H] [DecidableEq X] {π : H →* Perm X}
    (A : SlotSplit π) (O : SlotOrbit A.moving)
    (T : X → Type) [∀ x, Group (T x)]
    (ht : ∀ g x, Nonempty (T x ≃* T (π g x))) {w : ℕ}
    (L : ∀ j : A.Small, SmallGroup A.moving j (T j.val) w)

include ht in
theorem orbit_source (x : A.Small) :
    IsSection (MulAut (T x.val))
      (LocalProduct.groups (fun j => (L (O.embed j)).L) (O.kind x)) := by
  have he : Nonempty (T x.val ≃* T (O.embed (O.kind x)).val) := by
    rw [← O.kind_target]
    exact ht (O.transport x) x.val
  obtain ⟨e⟩ := he
  exact LocalProduct.liftSection _ _ ((L _).source.along_injective (MulAut.congr e.symm).toMonoidHom
    (MulAut.congr e.symm).injective)

def embedSmall : A.Small ↪ X := ⟨Subtype.val,Subtype.val_injective⟩

end SlotSplit

namespace Decomposition.Scheme

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d bound : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))
    {X U : Type} [Fintype X] [DecidableEq X]
    {π : S.stabilizerOver hk i →* Perm X} (A : SlotSplit π)
    (e : X ⊕ U ≃ D.X)
    (he : ∀ g x, (S.numberedMotion hk i).π g (e (.inl x)) = e (.inl (π g x)))
    (T : X → Type) [∀ x, Group (T x)] [∀ x, Finite (T x)]
    (ht : ∀ g x, Nonempty (T x ≃* T (π g x)))
    (count : 2 ^ Fintype.card X ≤ N.dimension ^ 2)
    (weight : 2 ^ GI.Selection.omegaSum (fun x => GI.Vector.Source.width (T x)) ≤ bound)
    {Ω : A.Big → Type} [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (J : ∀ j, Subgroup (Perm (Ω j)))
    (q : ∀ j : A.Big, SlotOrbit.Fix π j.val →* stabilizer (B j) (J j))
    (hJ : ∀ j, alternatingGroup (Ω j) ≤ J j)
    (L : ∀ j : A.Small, SmallGroup A.moving j (T j.val) (adaptiveWidth d N.dimension))
    (R : ∀ j, Normalized F (L j).L (S.numberedSlot i (A.place e j)))
    (Q : ∀ j, Normalized F (formal (B j) (J j)) (S.numberedSlot i (e (.inl j.val))))

def wideLabel (lineChart : ∀ j, S.numberedSlot i (e (.inr j)) ≃ₗ[F] F)
    (hr : ∀ j : A.Small, ∀ g : SlotOrbit.Fix A.moving j, ∃ c : Fˣ, ∀ v,
      (S.numberedMotion hk i).move g.val v (A.place e j) =
        (c : F) • (R j).act ((L j).read g) (v (A.place e j)))
    (hp : SlotSplit.Fixed (S.numberedMotion hk i) A e B J q Q)
    (slots : List A.Small) (all : ∀ x, x ∈ slots)
    (positions : List (A.Small ⊕ (Σ b, LetterType B b))) (full : ∀ x, x ∈ positions)
    (nodup : positions.Nodup) {h : A.Big → ℕ}
    (hlarge : ∀ j, (adaptive d N.dimension).d + 2 < 2 ^ (letters (B j)).card)
    (hb : ∀ j k, 2 ^ (B j k).card ≤ h j ^ 32) (hh : ∏ j, h j ≤ N.dimension) :
    WideLabel (S.family.actionOver hk i) bound := by
  let s := S.labelGens hk i
  have hs := S.labelGens_top hk i
  let O := SlotOrbit.scan A.moving s hs slots all
  let H := fun j => (L (O.embed j)).L
  let groups := LocalProduct.groups H
  let table := O.table B groups
  let read := fun j => (LocalProduct.iso H j).toMonoidHom.comp (L (O.embed j)).read
  let R' := LocalProduct.action H (fun j => R (O.embed j))
  let T' := S.markedTensor hk i A O e he B J hJ groups R' Q
  have hrep : SlotOrbit.Stationary (S.numberedMotion hk i) O (A.place e)
      (fun j => (L (O.embed j)).read) (fun j => R (O.embed j)) := fun j => hr (O.embed j)
  let checks := S.markedChecks hk i A O e he B J q hJ groups read R' Q
    lineChart hrep.product hp
  let lists := fun j => (L (O.embed j)).roster
  let roster := table.roster (adaptiveWidth d N.dimension) positions full nodup
    (LocalProduct.localList H lists) (LocalProduct.localList_full H lists
      (fun j => (L (O.embed j)).full)) (fun x =>
        (LocalProduct.size H (O.kind x)).le.trans (L (O.embed (O.kind x))).size)
  have hl : 2 ^ Fintype.card A.Big ≤ N.dimension ^ 2 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans count
  exact
    { G := ∀ j, H j
      X := A.Small ⊕ (Σ b, LetterType B b)
      colors := O.Rep ⊕ Key B
      layout := table.layout
      K := A.subgroup B J q
      formal := S.formalOver hk i T' _ _ checks roster
        (branchGens B J A.f (A.p B J q) s hs)
        (branchGens_top B J A.f (A.p B J q) s hs) (S.tensorBasis i)
      charge :=
        { I := X
          T := T
          assign := table.assignment T A.embedSmall (A.orbit_source O T ht L)
          count := count
          weight := weight }
      letters := mixed_letters B table hb hh
      index := (branch_index B J A.f (A.p B J q)).trans (branchCap_bound B hl hlarge hb hh) }

end Decomposition.Scheme
end GI.Vector.Coordinates
