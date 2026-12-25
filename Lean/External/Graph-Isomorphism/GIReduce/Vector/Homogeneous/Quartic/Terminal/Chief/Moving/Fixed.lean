module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Diagonal.Change
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Order

@[expose] public section

/-!
# The stabilizer action on an active matrix factor

Align the source and target at a fixed position. After extension
to the same field, this aligned lift still implements conjugation
on the original matrix factor.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct

variable {K G U X J : Type} [Field K] [Group G] [AddCommGroup U] [Module K U]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X}

section

variable {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (S : Decompose.System ρ (extend π J) V) (i : X) (g : G)

private theorem fixed_align {j : X} (h : j = i) (L : V (.inl j) ≃ₗ[K] V (.inl i))
    (e : ∀ A, S.f (.inl i) (L.conj A) = ρ.onEnd.act g (S.f (.inl j) A))
    (A : End K (V (.inl i))) :
    S.f (.inl i) ((TensorMotion.align (V := fun x => V (.inl x)) i h L).conj A) =
      ρ.onEnd.act g (S.f (.inl i) A) := by
  subst j
  exact e A

theorem fixed_acts (u : SlotOrbit.Fix π i) (A : End K (V (.inl i))) :
    S.f (.inl i) ((((moving S).slotAction i).act u).conj A) =
      ρ.onEnd.act u.val (S.f (.inl i) A) :=
  fixed_align S i u.val ((SlotOrbit.mem_fix π i u.val).mp u.property)
    (S.lift u.val (.inl i)) (S.realizes u.val (.inl i)) A

end

variable [Module.Finite K U] [Nontrivial U] {n : X ⊕ J → ℕ}
    (S : Decompose.System ρ (extend π J) (fun i => Fin (n i) → K))

theorem active_realizes (i : X) (g : SlotOrbit.Fix π i)
    (A : End K (Fin (n (.inl i)) → K)) :
    S.f (.inl i) ((((moving (S.change K)).slotAction i).act g).conj A) =
      ρ.onEnd.act g.val (S.f (.inl i) A) := by
  let a := (TensorProduct.lid K U).symm
  let T := S.f (.inl i)
  have h (z : End K (Fin (n (.inl i)) → K)) (v : U) :
      a (T z v) = (S.change K).f (.inl i) z (a v) :=
    Decompose.Diagonal.native_action T z v
  apply LinearMap.ext
  intro v
  apply a.injective
  rw [h,fixed_acts]
  change (ρ.act g.val).baseChange K
    ((S.change K).f (.inl i) A ((ρ.act g.val⁻¹).baseChange K (a v))) =
      a (ρ.act g.val (T A (ρ.act g.val⁻¹ v)))
  have e (g : G) (x : U) : (ρ.act g).baseChange K (a x) = a (ρ.act g x) := by
    rw [show a = (TensorProduct.lid K U).symm from rfl,TensorProduct.lid_symm_apply,
      TensorProduct.lid_symm_apply,LinearMap.baseChange_tmul]
  rw [e,← h,e]

end GI.Vector.Coordinates.Join

