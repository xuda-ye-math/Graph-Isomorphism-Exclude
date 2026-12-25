module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Marked

@[expose] public section

/-!
# Checks using the stationary small and large actions

Only a fixed-slot scalar comparison on each large slot and one on each
small representative is needed. Replacing a local group by its copy
in the common product preserves this comparison.
-/

noncomputable section

namespace GI.Vector.Coordinates

open Equiv GI.Vector.Source.Atoms GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate

namespace SlotOrbit

variable {F H I S : Type} [Field F] [Group H] [DecidableEq S] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    {M : TensorMotion F W H} {π : H →* Perm S} {O : SlotOrbit π} {ι : S → I}
    {A : O.Rep → Type} [∀ j, Group (A j)]
    {q : ∀ j, Fix π (O.embed j) →* A j}
    {R : ∀ j, Normalized F (A j) (W (ι (O.embed j)))}

theorem Stationary.product (hr : Stationary M O ι q R) :
    Stationary M O ι (fun j => (LocalProduct.iso A j).toMonoidHom.comp (q j))
      (LocalProduct.action A R) := by
  intro j u
  obtain ⟨c,hc⟩ := hr j u
  refine ⟨c,fun v => ?_⟩
  change _ = (c : F) • (R j).act
    ((LocalProduct.iso A j).symm (LocalProduct.iso A j (q j u))) _
  rw [MulEquiv.symm_apply_apply,hc]

end SlotOrbit

namespace Decomposition.Scheme

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))
    {X T G : Type} [Group G] [Fintype X] [DecidableEq X]
    {π : S.stabilizerOver hk i →* Perm X} (A : SlotSplit π)
    (O : SlotOrbit A.moving) (e : X ⊕ T ≃ D.X)
    (he : ∀ g x, (S.numberedMotion hk i).π g (e (.inl x)) = e (.inl (π g x)))
    {Ω : A.Big → Type} [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (J : ∀ j, Subgroup (Perm (Ω j)))
    (q : ∀ j : A.Big, SlotOrbit.Fix π j.val →* stabilizer (B j) (J j))
    (hJ : ∀ j, alternatingGroup (Ω j) ≤ J j)
    (groups : O.Rep → Subgroup G)
    (k : ∀ j, SlotOrbit.Fix A.moving (O.embed j) →* groups j)
    (R : ∀ j, Normalized F (groups j) (S.numberedSlot i (A.place e (O.embed j))))
    (Q : ∀ j, Normalized F (formal (B j) (J j)) (S.numberedSlot i (e (.inl j.val))))

abbrev markedTensor :=
  SlotOrbit.tensor (S.numberedMotion hk i) O (A.place e)
    (SlotSplit.smallAction _ A e he) (A.moves e) (A.smallEquiv e) (A.smallPlace e)
    B groups R (A.pinned e B J hJ Q)

def markedChecks
    (lineChart : ∀ j, S.numberedSlot i (e (.inr j)) ≃ₗ[F] F)
    (hr : SlotOrbit.Stationary (S.numberedMotion hk i) O (A.place e) k R)
    (hp : SlotSplit.Fixed (S.numberedMotion hk i) A e B J q Q) :
    S.checksOver hk i (S.markedTensor hk i A O e he B J hJ groups R Q)
      (A.subgroup B J q) (O.image B groups k J A.f (A.p B J q) hJ) :=
  S.orbitChecks hk i O (A.place e) (SlotSplit.smallAction _ A e he)
    (A.moves e) (A.smallEquiv e) (A.smallPlace e) B groups k R (A.pinned e B J hJ Q)
    J A.f (A.p B J q) hJ (SlotSplit.line e) (SlotSplit.lineSpace e lineChart)
    (A.line_out e) (fun g => SlotSplit.line_stable _ e he g.val) hr
    (SlotSplit.pin_factor _ A e B J q hJ Q hp)

end Decomposition.Scheme
end GI.Vector.Coordinates
