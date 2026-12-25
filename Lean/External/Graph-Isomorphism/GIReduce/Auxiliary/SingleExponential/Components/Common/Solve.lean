module

public import GIReduce.Auxiliary.SingleExponential.Components.Common.Test

@[expose] public section

/-!
# Solving a simultaneous correction in the physical coefficient algebra

The search always takes place in coefficient coordinates. Its
answer is sent to the ambient algebra and multiplied by the
calibrated lift of the requested label.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Common

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches MulOpposite Module

variable {p : ℕ} [Fact p.Prime] {G W Z : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W]
    {B : Family (ZMod p) G W} {σ : RightAction G Z} {c : Z → B.Center}
    (D : Leaves B.motion σ c) {m : ℕ} (b : Basis (Fin m) (ZMod p) B.coeff)

def seek (v : Values c) : Option B.coeffˣ :=
  find b (joint D).toSubmodule (space D v)

theorem seek_some {v : Values c} {u : B.coeffˣ} (h : seek D b v = some u) :
    u.val ∈ space D v := by
  rw [← find_some b _ _ h]
  exact ⟨1,(joint D).one_mem,one_mul _⟩

theorem seek_iff (v : Values c) :
    (seek D b v).isSome ↔ ∃ u : B.coeffˣ, u.val ∈ space D v := by
  constructor
  · intro h
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,seek_some D b e⟩
  · rintro ⟨u,e⟩
    rw [seek,find_iff]
    refine ⟨u,?_⟩
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (translate e x).mp hx
    · intro ha
      have k : a * (u⁻¹).val * u.val = a := by rw [mul_assoc,Units.inv_mul,mul_one]
      exact ⟨_,(translate e _).mpr (k.symm ▸ ha),k⟩

def lift (B : Family (ZMod p) G W) (g : G) (u : B.coeffˣ) : Wˣ :=
  Units.map B.coeff.val.toMonoidHom u * B.lift g

omit [Finite W] in
theorem permitted (g : G) (u : B.coeffˣ) : B.allows g (lift B g u) :=
  B.correct (a := Units.map B.coeff.val.toMonoidHom u) u.val.property g

theorem adjust (g : G) (u : B.coeffˣ) : B.adjust (permitted g u) = u := by
  apply Units.ext
  apply Subtype.ext
  change (lift B g u * (B.lift g)⁻¹).val = _
  rw [lift,mul_inv_cancel_right]
  rfl

theorem source_test (g : G) :
    (seek D b (anchors D g)).isSome ↔ ∃ u, Source D g u := by
  rw [seek_iff]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨_,(source_iff D (permitted g u)).mpr (by rwa [adjust])⟩
  · rintro ⟨u,h⟩
    exact ⟨_,(source_iff D h.allowed).mp h⟩

theorem target_test : (seek D b D.V).isSome ↔ ∃ u, Target D 1 u := by
  rw [seek_iff]
  constructor
  · rintro ⟨u,e⟩
    exact ⟨_,(shift_iff D (permitted 1 u)).mpr (by rwa [adjust])⟩
  · rintro ⟨u,h⟩
    exact ⟨_,(shift_iff D h.allowed).mp h⟩

end GI.Auxiliary.SingleExponential.Components.Common
