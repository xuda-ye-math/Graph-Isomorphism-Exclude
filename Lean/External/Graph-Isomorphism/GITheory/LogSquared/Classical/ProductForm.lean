module

public import GITheory.LogSquared.Classical.FourthPower

@[expose] public section

/-!
# Independent multipliers on a product

Each factor can have its own central group and central character.
The product detects a nonzero index by testing just one component.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Multiplicative Module TensorProduct

variable {U Z P B K : Type*} [AddCommGroup U] [AddCommGroup Z]
    [AddCommGroup P] [AddCommGroup B] [Field K] (D : Data U Z K) (C : Data P B K)

def productForm : U × P →+ U × P →+ Z × B where
  toFun u :=
    { toFun := fun v => (D.c u.1 v.1,C.c u.2 v.2)
      map_zero' := by simp
      map_add' := fun v w => by simp }
  map_zero' := by ext <;> simp
  map_add' := fun u v => by ext <;> simp

def productChar : Multiplicative (Z × B) →* Kˣ where
  toFun z := D.χ (ofAdd z.toAdd.1) * C.χ (ofAdd z.toAdd.2)
  map_one' := by simp
  map_mul' := fun z w => by simp only [toAdd_mul,Prod.fst_add,Prod.snd_add,ofAdd_add,map_mul]; ac_rfl

def product : Data (U × P) (Z × B) K where
  c := D.productForm C
  χ := D.productChar C
  detect := by
    rintro ⟨u,v⟩ h
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h (Prod.ext hu hv)
      obtain ⟨w,hw⟩ := C.detect v hv
      exact ⟨(0,w),by simpa [productForm,productChar] using hw⟩
    obtain ⟨w,hw⟩ := D.detect u hu
    exact ⟨(w,0),by simpa [productForm,productChar] using hw⟩

theorem product_phase (z w : U × P) :
    (D.product C).phase z w = D.phase z.1 w.1 * C.phase z.2 w.2 := rfl

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (A : U → (V ≃ₗ[K] V)) (T : P → (W ≃ₗ[K] W))

noncomputable def paired (z : U × P) : V ⊗[K] W ≃ₗ[K] V ⊗[K] W :=
  TensorProduct.congr (A z.1) (T z.2)

theorem product_acts (ha : D.Acts A) (hb : C.Acts T) : (D.product C).Acts (paired A T) := by
  intro z w x
  induction x with
  | tmul x y =>
    simp only [paired,congr_tmul,ha z.1 w.1,hb z.2 w.2,Prod.fst_add,Prod.snd_add,
      smul_tmul_smul,product_phase]
  | add u v hu hv => rw [map_add,map_add,map_add,smul_add,hu,hv]

theorem product_symmetry (p : U ≃+ U) (q : P ≃+ P) (R : V ≃ₗ[K] V) (S : W ≃ₗ[K] W)
    (h : Implements A p R) (k : Implements T q S) :
    Implements (paired A T) (p.prodCongr q) (TensorProduct.congr R S) := by
  intro z x
  induction x with
  | tmul x y =>
    simp only [paired,congr_tmul,h z.1,k z.2]
    rfl
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end GI.LogSquared.Classical.Twist.Data
