module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route

@[expose] public section

/-!
# Matching the mixed action before and after installation

An ambient operator is the extension of the recorded local actions.
The change to the displayed basis only changes the coordinate view.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

abbrev mixedWreathAct {p d b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {S : Coordinate.Chart N} {i : Fin S.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : S.Action i F V}
    (D : Coordinate.WideLabel A b) (w : D.layout.ambient) := D.formal.model.act w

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


omit [DecidableEq P] in
theorem wide_action (lineChart : ∀ j, S.numberedSlot i (e (.inr j)) ≃ₗ[F] F)
    (hr : ∀ j : A.Small, ∀ g : SlotOrbit.Fix A.moving j, ∃ c : Fˣ, ∀ v,
      (S.numberedMotion hk i).move g.val v (A.place e j) =
        (c : F) • (R j).act ((L j).read g) (v (A.place e j)))
    (hp : SlotSplit.Fixed (S.numberedMotion hk i) A e B J q Q)
    (slots : List A.Small) (all : ∀ x, x ∈ slots)
    (positions : List (A.Small ⊕ (Σ b, LetterType B b))) (full : ∀ x, x ∈ positions)
    (nodup : positions.Nodup) {h : A.Big → ℕ}
    (hlarge : ∀ j, (adaptive d N.dimension).d + 2 < 2 ^ (letters (B j)).card)
    (hb : ∀ j k, 2 ^ (B j k).card ≤ h j ^ 32) (hh : ∏ j, h j ≤ N.dimension)
    {n : ℕ} (basis : Module.Basis (Fin n) F (S.family.W (S.family.numbering i))) :
    let O := SlotOrbit.scan A.moving (S.labelGens hk i) (S.labelGens_top hk i) slots all
    let H := fun j => (L (O.embed j)).L
    let groups := LocalProduct.groups H
    let R' := LocalProduct.action H (fun j => R (O.embed j))
    let T' := S.markedTensor hk i A O e he B J hJ groups R' Q
    let W := S.wideLabel hk i A e he T ht count weight B J q hJ L R Q
      lineChart hr hp slots all positions full nodup hlarge hb hh
    ∀ w : (O.table B groups).AmbientAt,
      mixedWreathAct (W.inBasis basis) w = T'.extension.operator w :=
  fun _ => rfl

end Decomposition.Scheme
end GI.Vector.Coordinates

end
