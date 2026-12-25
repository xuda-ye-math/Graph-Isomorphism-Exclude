module

public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.IdealTransport
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.FieldStab
public import GITheory.Auxiliary.SingleExponential.Components.Synchronization.Bridge.Model

@[expose] public section

/-!
# Pulling both sides of a row into the same corner

Write r g = h t with h fixing the center field. Pull the source by
r and the target by t. The inner automorphism for h changes the common
unit bijectively. It is used only in the proof of exactness.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

open GI.Auxiliary.SingleExponential.Operators Ideals Subfields

namespace IdealRows

variable {F G I : Type} [Field F] [Group G] {ρ : RightAction G I}
    {C : I → Type} [∀ i, Ring (C i)] [∀ i, Algebra F (C i)]
    (M : Motion F ρ C) {i j k : I} {r g h t : G}

open Bridge in
theorem field_inner [Finite F] [∀ i, Finite (C i)] [∀ i, IsSimpleRing (C i)]
    (a : h ∈ fieldStab M i) (p : ρ.act i h = i) :
    ∃ s : (C i)ˣ, M.pull p = inner F s := by
  obtain ⟨_,fixes⟩ := a
  let e := cφ F C i
  have fixed (z : CK F C i) : matPull M p (Matrix.scalar _ z) = Matrix.scalar _ z := by
    rw [← cφ_emb (F := F) (C := C) i,matPull_apply,fixes]
    exact (Subalgebra.mem_center_iff (R := F)).mpr (emb_central i z)
  obtain ⟨u,hu⟩ := InnerMatrix.inner (matPull M p).toRingEquiv fixed
  obtain ⟨v,hv⟩ := (Units.mapEquiv e.toMulEquiv).surjective u
  refine ⟨v,?_⟩
  ext x
  apply e.injective
  change cφ F C i (M.pull p x) = e (v.val * x * (v⁻¹).val)
  rw [← matPull_apply,map_mul,map_mul]
  have hv' : e (v⁻¹).val = (u⁻¹).val := by
    rw [← hv,← map_inv]
    rfl
  rw [hv',show e v.val = u.val from congrArg Units.val hv]
  exact hu (e x)

section Rebase

variable (a : ρ.act i r = j) (b : ρ.act j g = k)
    (p : ρ.act i h = i) (d : ρ.act i t = k) (s : (C i)ˣ)

def adjust (u : (C j)ˣ) : (C i)ˣ :=
  M.mul a b 1 u * (M.mul p d 1 1)⁻¹ * s

theorem onto : Function.Surjective (adjust M a b p d s) := by
  intro v
  obtain ⟨u,e⟩ := (M.send_bijective a).surjective
    (v * s⁻¹ * M.mul p d 1 1 * (M.twist a b)⁻¹)
  exact ⟨u,by rw [adjust,Motion.mul,one_mul,e,inv_mul_cancel_right,mul_inv_cancel_right,
    inv_mul_cancel_right]⟩

variable (eq : r * g = h * t) (hs : M.pull p = inner F s)
include eq hs

theorem align (u : (C j)ˣ) (x : C k) :
    M.pull a (carry (M.pull b) u x) = inner F (adjust M a b p d s u) (M.pull d x) := by
  have left := carry_product M a b 1 u x
  have right := carry_product M p d 1 1 x
  have one {A B : Type} [Ring A] [Ring B] [Algebra F A] [Algebra F B]
      (e : A ≃ₐ[F] B) (y : A) : carry e 1 y = e y := by
    rw [carry_apply,Units.val_one,inv_one,Units.val_one,one_mul,mul_one]
  rw [one] at left
  rw [one,one,hs] at right
  rw [← left,Bridge.pull_congr M eq (chain a b) (chain p d)]
  have f (v : (C i)ˣ) (z : C i) : inner F v z = v.val * z * (v⁻¹).val := rfl
  have key (v w : (C i)ˣ) (z : C i) :
      inner F (v * w⁻¹ * s) z = inner F (v * w⁻¹) (inner F s z) := by
    simp only [f,Units.val_mul,mul_inv_rev,mul_assoc]
  rw [adjust,key,← right]
  simp only [carry_apply,f,mul_inv_rev,inv_inv,
    Units.val_mul,mul_assoc,Units.inv_mul_cancel_left]

theorem rebase (u : (C j)ˣ) (U : Ideal (C j)) (V : Ideal (C k)) :
    Maps (U.restrictScalars F) (V.restrictScalars F) (carry (M.pull b) u) ↔
      ∀ x, x ∈ transported (M.pull a) U ↔
        x * (adjust M a b p d s u).val ∈ transported (M.pull d) V := by
  rw [← inner_iff (F := F)]
  have e (x : C k) : inner F (adjust M a b p d s u) (M.pull d x) ∈ transported (M.pull a) U ↔
      carry (M.pull b) u x ∈ U := by
    rw [← align M a b p d s eq hs,transported_mem]
  constructor
  · intro m y
    obtain ⟨x,rfl⟩ := (M.pull d).surjective y
    exact ((transported_mem _ _ _).trans (m x)).trans (e x).symm
  exact fun m x => (((transported_mem (M.pull d) V x).symm).trans (m _)).trans (e x)

end Rebase

end IdealRows

end GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
