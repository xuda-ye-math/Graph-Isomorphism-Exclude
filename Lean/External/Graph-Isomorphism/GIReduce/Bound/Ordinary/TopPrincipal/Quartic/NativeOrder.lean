module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Refinement
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Kernel
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Slot
public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.RefinementMotion

@[expose] public section

/-!
# The projective order on a refined native slot

For an element stabilizing one index, the refined lift and the
original layer lift implement the same conjugation on that factor.
The other indices are unrestricted.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Refinement

open Module GI.FiniteAlgebra Equiv

variable {X G K U J B : Type} [Field K] [AddCommGroup U] [Module K U] [Group G]
    {ρ : LinearRight K G U} {n : X → ℕ} {S : System ρ 1 (fun i => Fin (n i) → K)}
    {p : J → X} {q : B → X} {Y : J → Type} (R : Refinement S p q Y)

abbrev movingPerm : G →* Perm (Σ j, Y j) :=
  (Perm.sigmaCongrRightHom Y).comp (MonoidHom.pi R.τ)

abbrev moving := Join.moving (π := R.movingPerm) R.system

variable (j : J) (y : Y j) (g : SlotOrbit.Fix R.movingPerm ⟨j,y⟩)

theorem fixes : R.τ j g.val y = y := by
  have h := (SlotOrbit.mem_fix R.movingPerm ⟨j,y⟩ g.val).mp g.property
  exact eq_of_heq (Sigma.mk.inj h).2

private theorem fixed_conj {z : Y j} (h : z = y)
    (L : (Fin (R.r j z) → K) ≃ₗ[K] (Fin (R.r j y) → K))
    (he : ∀ A, R.sub j y (L.conj A) = (S.lift g.val (p j)).conj (R.sub j z A))
    (A : End K (Fin (R.r j y) → K)) :
    R.sub j y ((TensorMotion.align (V := fun x => Fin (R.dim (.inl x)) → K)
      (F := K) ⟨j,y⟩ (congrArg (Sigma.mk j) h) L).conj A) =
      (S.lift g.val (p j)).conj (R.sub j y A) := by
  subst z
  exact he A

theorem fixed_realizes (A : End K (Fin (R.r j y) → K)) :
    R.sub j y (((R.moving.slotAction ⟨j,y⟩).act g).conj A) =
      (S.lift g.val (p j)).conj (R.sub j y A) :=
  R.fixed_conj j y g (R.fixes j y g) (R.system.lift g.val (.inl ⟨j,y⟩))
    (R.realizes g.val j y) A

end GI.Vector.Coordinates.Decompose.Refinement

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Coordinates.ChiefSection

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

theorem native_order (x : C.activeSlots) :
    Nat.card (ProjectiveImage.image (C.refinement.moving.slotAction x)).range ≤
      Nat.card (MulAut (C.activeSeries.slotType x)) := by
  rcases x with ⟨j,y⟩
  let R := C.refinement
  let H := SlotOrbit.Fix R.movingPerm ⟨j,y⟩
  let α := (C.activeSeries.action j.val).comp H.subtype
  have hm : ∀ g : H, Simple.Moves (α g) y y := by
    intro g
    have h := Simple.moves_factorPerm (C.activeSeries.action j.val g.val) y
    have he : Simple.factorPerm (C.activeSeries.action j.val g.val) y = y := R.fixes j y g
    rw [he] at h
    exact h
  exact Power.MatrixFactor.order α hm (C.simpleFactor j.val y) (R.moving.slotAction ⟨j,y⟩)
    (fun g => C.nativeSystem.lift g.val j.val.val) (R.fixed_realizes j y)
    (fun g => C.power_normalized j.val g.val)

end GI.Vector.Affine.Frame.Chief
