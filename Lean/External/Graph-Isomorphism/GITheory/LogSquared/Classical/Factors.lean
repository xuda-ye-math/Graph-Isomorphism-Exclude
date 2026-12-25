module

public import GITheory.LogSquared.Classical.ProductForm
public import GITheory.LogSquared.Classical.Readout

@[expose] public section

/-!
# Tensoring the implementing factors

The product multiplier permits a single fourth-power argument
at the end of the chain, without rearranging tensor factors.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {K G V W : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))

noncomputable def tensorAction : G →* (V ⊗[K] W ≃ₗ[K] V ⊗[K] W) where
  toFun g := TensorProduct.congr (ρ g) (σ g)
  map_one' := by
    rw [map_one,map_one]
    apply LinearEquiv.ext
    intro x
    induction x with
    | tmul x y => rw [congr_tmul]; rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  map_mul' g h := by rw [map_mul,map_mul,TensorProduct.congr_mul]

structure Factors (U Z : Type*) [AddCommGroup U] [AddCommGroup Z] [MulAction G U]
    [Fintype U] (p : ℕ) (ρ : G →* (V ≃ₗ[K] V)) where
  form : Data U Z K
  op : U → (V ≃ₗ[K] V)
  shift : G → (U ≃+ U)
  action : ∀ g u, shift g u = g • u
  exponent : ∀ u : U, p • u = 0
  matrix : form.Acts op
  size : Fintype.card U = (finrank K V)^2
  realizes : ∀ g, Implements op (shift g) (ρ g)

variable {U Z P B : Type*} [AddCommGroup U] [AddCommGroup Z]
    [AddCommGroup P] [AddCommGroup B] [Fintype U] [Fintype P]
    [MulAction G U] [MulAction G P] {p : ℕ}
    [FiniteDimensional K V] [FiniteDimensional K W]

noncomputable def Factors.join (F : Factors U Z p ρ) (H : Factors P B p σ) :
    Factors (U × P) (Z × B) p (tensorAction ρ σ) where
  form := F.form.product H.form
  op := paired F.op H.op
  shift g := (F.shift g).prodCongr (H.shift g)
  action g u := Prod.ext (F.action g u.1) (H.action g u.2)
  exponent u := by ext <;> simp [F.exponent,H.exponent]
  matrix := product_acts _ _ _ _ F.matrix H.matrix
  size := by rw [Fintype.card_prod,F.size,H.size,Module.finrank_tensorProduct,mul_pow]
  realizes g := product_symmetry _ _ _ _ _ _ (F.realizes g) (H.realizes g)

theorem Factors.permuted [Group.IsPerfect G] [Fact p.Prime] (F : Factors U Z p ρ) :
    ∃ b : Basis (U × U) K (Fourth K V),
      ∀ (g : G) z, squareAction (squareAction ρ) g (b z) = b (g • z) := by
  obtain ⟨b,h⟩ := F.form.permutation_fourth F.op F.shift ρ F.matrix F.size F.realizes p F.exponent
  refine ⟨b,?_⟩
  rintro g ⟨u,v⟩
  rw [h,F.action,F.action]
  rfl

end GI.LogSquared.Classical.Twist.Data
