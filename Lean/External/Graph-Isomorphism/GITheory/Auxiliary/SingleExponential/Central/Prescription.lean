module

public import GITheory.Auxiliary.SingleExponential.Operators.Motion
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Algebra.Pi

@[expose] public section

/-!
# Prescribed semilinear block motion

Matrices act on rows. The two factor matrices are written over the
destination field, after the field change on the original coordinates.
The second matrix is specified projectively. The first can be singular.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

structure Prescription (F G I : Type) [Field F] [Group G] where
  ρ : RightAction G I
  K : I → Type
  [field : ∀ i, Field (K i)]
  [algebra : ∀ i, Algebra F (K i)]
  [finite : ∀ i, Finite (K i)]
  p : I → ℕ
  d : I → ℕ
  hp : ∀ i, 0 < p i
  hd : ∀ i, 0 < d i
  p_eq : ∀ {i j g}, ρ.act i g = j → p i = p j
  d_eq : ∀ {i j g}, ρ.act i g = j → d i = d j
  σ : ∀ {i j g}, ρ.act i g = j → K i ≃ₐ[F] K j
  δ : ∀ {i j g}, ρ.act i g = j → Matrix (Fin (d i)) (Fin (d j)) (K j)
  σ_one : ∀ i x, σ (ρ.act_one i) x = x
  σ_mul : ∀ {i j k g h} (a : ρ.act i g = j) (b : ρ.act j h = k) x,
    σ b (σ a x) = σ (chain a b) x
  δ_one : ∀ i, δ (ρ.act_one i) = 1
  δ_mul : ∀ {i j k g h} (a : ρ.act i g = j) (b : ρ.act j h = k),
    ∃ c : (K k)ˣ, (δ a).map (σ b) * δ b = c.val • δ (chain a b)

attribute [instance] Prescription.field Prescription.algebra Prescription.finite

namespace Prescription

variable (P : Prescription F G I)

abbrev Axes (i : I) := Fin (P.p i) × Fin (P.d i)
abbrev Block (i : I) := P.Axes i → P.K i
abbrev W := ∀ i, P.Block i
abbrev Free (i j : I) := Matrix (Fin (P.p i)) (Fin (P.p j)) (P.K j)

variable {i j k : I} {g h : G}
    (a : P.ρ.act i g = j) (b : P.ρ.act j h = k)

def tensor (A : P.Free i j) : P.Block i →ₗ[F] P.Block j where
  toFun w := (P.σ a ∘ w) ᵥ* (A ⊗ₖ P.δ a)
  map_add' x y := by
    rw [show P.σ a ∘ (x+y) = P.σ a ∘ x + P.σ a ∘ y from funext fun _ => map_add _ _ _,
      add_vecMul]
  map_smul' c x := by
    rw [show P.σ a ∘ (c • x) = c • (P.σ a ∘ x) from funext fun _ => map_smul _ _ _,
      smul_vecMul]
    rfl

def Fits (V : P.Block i →ₗ[F] P.Block j) : Prop :=
  ∃ A : P.Free i j, V = P.tensor a A

def Allowed (g : G) (S : End F P.W) : Prop :=
  ∀ i j, ∀ e : P.ρ.act i g = j, ∃ A : P.Free i j, ∀ w,
    S w j = (P.σ e ∘ w i) ᵥ* (A ⊗ₖ P.δ e)

theorem criterion (S : End F P.W) :
    P.Allowed g S ↔ ∀ i j, ∀ e : P.ρ.act i g = j, ∃ V, P.Fits e V ∧
      ∀ w, S w j = V (w i) := by
  constructor
  · intro hs i j e
    obtain ⟨A,hA⟩ := hs i j e
    exact ⟨_,⟨A,rfl⟩,hA⟩
  intro hs i j e
  obtain ⟨_,⟨A,rfl⟩,hA⟩ := hs i j e
  exact ⟨A,hA⟩

end Prescription
end GI.Auxiliary.SingleExponential.Central
