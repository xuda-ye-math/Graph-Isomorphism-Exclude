module

public import GITheory.LogSquared.Classical.Implement
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-!
# Doubling an index group and its character action

Taking a tensor square adds the two biadditive exponents. A nonzero
coordinate is still detected by pairing within that coordinate.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct Multiplicative

variable {U Z K : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K] (D : Data U Z K)

def doubleForm : (U × U) →+ (U × U) →+ Z where
  toFun u :=
    { toFun := fun v => D.c u.1 v.1 + D.c u.2 v.2
      map_zero' := by simp
      map_add' := fun v w => by simp only [Prod.fst_add,Prod.snd_add,map_add]; abel }
  map_zero' := by ext; simp
  map_add' := fun u v => by
    ext
    simp only [Prod.fst_add,Prod.snd_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    abel

def doubled : Data (U × U) Z K where
  c := D.doubleForm
  χ := D.χ
  detect := by
    rintro ⟨u,v⟩ h
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h (Prod.ext hu hv)
      obtain ⟨w,hw⟩ := D.detect v hv
      exact ⟨(0,w),by simpa [doubleForm] using hw⟩
    obtain ⟨w,hw⟩ := D.detect u hu
    exact ⟨(w,0),by simpa [doubleForm] using hw⟩

theorem doubled_phase (z w : U × U) :
    D.doubled.phase z w = D.phase z.1 w.1 * D.phase z.2 w.2 := by
  unfold phase
  change (↑(D.χ (ofAdd (D.c z.1 w.1 + D.c z.2 w.2))) : K) = _
  rw [ofAdd_add,map_mul,Units.val_mul]

variable {V : Type*} [AddCommGroup V] [Module K V] (A : U → (V ≃ₗ[K] V))

noncomputable def pair (z : U × U) : V ⊗[K] V ≃ₗ[K] V ⊗[K] V :=
  TensorProduct.congr (A z.1) (A z.2)

theorem pair_acts (ha : D.Acts A) : D.doubled.Acts (pair A) := by
  intro z w x
  induction x with
  | tmul x y =>
    simp only [pair,congr_tmul,ha z.1 w.1,ha z.2 w.2,Prod.fst_add,Prod.snd_add,smul_tmul_smul,doubled_phase]
  | add u v hu hv => rw [map_add,map_add,map_add,smul_add,hu,hv]

theorem pair_symmetry (p : U ≃+ U) (R : V ≃ₗ[K] V) (h : Implements A p R) :
    Implements (pair A) (p.prodCongr p) (TensorProduct.congr R R) := by
  intro z x
  induction x with
  | tmul x y =>
    simp only [pair,congr_tmul,h z.1,h z.2]
    rfl
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end GI.LogSquared.Classical.Twist.Data
