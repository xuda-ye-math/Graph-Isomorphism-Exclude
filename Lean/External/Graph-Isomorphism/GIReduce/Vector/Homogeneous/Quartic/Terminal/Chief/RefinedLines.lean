module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Displayed
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Units

@[expose] public section

/-!
# Moving an ordered family into a refined slot

The refinement uses the scalar extension of the old coordinates.
Over the native field the two actions differ by a scalar. Keep the
basis, all its indices and the induced permutation of the indices.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {σ τ : ProjectiveRight F G V}
    (h : ∀ g, ∃ c : Fˣ, ∀ v, τ.act g v = (c : F) • σ.act g v)
    (A : LineBasis (projectiveFour σ))

theorem moved_by_scalar (h : ∀ g, ∃ c : Fˣ, ∀ v, τ.act g v = (c : F) • σ.act g v)
    (A : LineBasis (projectiveFour σ)) (g : G) (i : A.I) :
    ∃ u : Fˣ, (projectiveFour τ).act g (A.b i) = (u : F) • A.b (A.index i g) := by
  obtain ⟨c,hc⟩ := h g
  obtain ⟨b,hb⟩ := A.moves_index i g
  refine ⟨c^4*b, ?_⟩
  rw [Units.val_mul, mul_smul, ← hb]
  exact Normalized.fourth_scale _ _ c hc _

section Numbering
variable {I : Type} [Fintype I] (b : Module.Basis I F V) (act : I → G → I)
    (ok : ∀ g i, ∃ u : Fˣ, τ.act g (b i) = (u : F) • b (act i g))

def LineBasis.fromIndices {I : Type} [Fintype I] (b : Module.Basis I F V)
    (act : I → G → I) (ok : ∀ g i, ∃ u : Fˣ, τ.act g (b i) = (u : F) • b (act i g)) :
    LineBasis τ where
  I := I
  b := b
  moves g i := ⟨act i g, ok g i⟩

theorem LineBasis.fromIndices_eq (i : I) (g : G) :
    (LineBasis.fromIndices b act ok).index i g = act i g := by
  obtain ⟨a,ha⟩ := (LineBasis.fromIndices b act ok).moves_index i g
  obtain ⟨b',hb⟩ := ok g i
  exact (LineBasis.fromIndices b act ok).unique a b' (ha.symm.trans hb)

theorem LineBasis.fromIndices_order {n : ℕ} (e : Fin n ≃ I)
    (ok : ∀ g i, ∃ u : Fˣ, τ.act g (b i) = (u : F) • b (act i g)) :
    ∃ (B : LineBasis τ) (r : Fin n ≃ B.I),
      (∀ i, B.b (r i) = b (e i)) ∧
      (∀ i j, Decompose.Units.matrix B.b (r i) (r j) = Decompose.Units.matrix b (e i) (e j)) ∧
      (∀ i g, r.symm (B.index (r i) g) = e.symm (act (e i) g)) :=
  ⟨LineBasis.fromIndices b act ok, e, fun _ => rfl, fun _ _ => rfl,
    fun i g => congrArg e.symm (LineBasis.fromIndices_eq b act ok (e i) g)⟩

end Numbering

private theorem native_tensor (F : Type) [Field F] (n : ℕ) (w : Fin n → F) :
    Isotropic.e F F n (1 ⊗ₜ[F] w) = w := by
  funext i
  rw [Isotropic.e_tmul, one_mul]
  rfl

theorem native_prop {n : ℕ} (u v : ProjectiveRight F G (Fin n → F))
    (he : ∀ g, ∃ a : Fˣ, ∀ w,
      v.act g (Isotropic.e F F n w) = (a : F) •
        Isotropic.e F F n ((u.act g).baseChange F F _ _ w)) :
    ∀ g, ∃ c : Fˣ, ∀ w, v.act g w = (c : F) • u.act g w := by
  intro g
  obtain ⟨c,hc⟩ := he g
  refine ⟨c,fun w => ?_⟩
  have h := hc (1 ⊗ₜ[F] w)
  rw [LinearEquiv.baseChange_tmul, native_tensor, native_tensor] at h
  exact h

end GI.Vector.Coordinates

namespace GI.Vector.Affine.Frame.Chief

open GI.FiniteAlgebra GI.Vector.Coordinates

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] (C : N.Chief)
    (j : C.otherSlots)

abbrev slotMotion :=
  (Join.line (π := C.activePerm) (C.refined N.powerBase.K) j).toProjectiveRight

variable {σ : ProjectiveRight N.powerBase.K N.G (Fin (C.nativeDim j.val) → N.powerBase.K)}
    (he : σ = C.nativeMotion j.val)

include he in
theorem slot_scale : ∀ g, ∃ c : N.powerBase.Kˣ, ∀ w,
      (C.slotMotion j).act g w = (c : N.powerBase.K) • σ.act g w := by
  subst σ
  exact native_prop _ _ (fun g => C.refinement.other N.powerBase.K g j)

variable (A : LineBasis (projectiveFour σ))

include he in
theorem slot_moves (g : N.G) (i : A.I) :
    ∃ u : N.powerBase.Kˣ, (projectiveFour (C.slotMotion j)).act g (A.b i) =
      (u : N.powerBase.K) • A.b (A.index i g) :=
  moved_by_scalar (C.slot_scale j he) A g i

def refineLines (he : σ = C.nativeMotion j.val) (A : LineBasis (projectiveFour σ)) :
    C.NativeLines j :=
  LineBasis.fromIndices A.b A.index (C.slot_moves j he A)

include he in
/-- Each computed diagonal projector is retained at the same position.
The order need not agree with an independently chosen line basis. -/
theorem refineLines_order {n : ℕ} (e : Fin n ≃ A.I) :
    ∃ (B : C.NativeLines j) (r : Fin n ≃ B.I),
      (∀ i, B.b (r i) = A.b (e i)) ∧
      (∀ i l, Decompose.Units.matrix B.b (r i) (r l) = Decompose.Units.matrix A.b (e i) (e l)) ∧
      (∀ i g, r.symm (B.index (r i) g) = e.symm (A.index (e i) g)) :=
  LineBasis.fromIndices_order (τ := projectiveFour (C.slotMotion j))
    A.b A.index e (C.slot_moves j he A)

end GI.Vector.Affine.Frame.Chief
