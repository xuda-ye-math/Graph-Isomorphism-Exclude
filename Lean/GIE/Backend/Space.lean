module

public import GIE.Backend.Acting
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

/-! # Numbered linear spaces and the semantic contract of a coprime query -/

noncomputable section

namespace GIE

open GI GI.FiniteAlgebra

structure Space (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  n : ℕ
  encode : V ≃ₗ[K] Fin n → K

namespace Space

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (s : Space K V)

def basis := (Pi.basisFun K (Fin s.n)).map s.encode.symm

def coords := Coordinates.fromBasis s.basis

@[simp] theorem height : s.coords.gens.length = s.n := by simp [coords,Coordinates.fromBasis]
@[simp] theorem width : s.coords.tests.length = s.n := by simp [coords,Coordinates.fromBasis]

theorem unit (i : Fin s.n) : s.basis i = s.encode.symm (Pi.single i 1) := by
  rw [basis,Module.Basis.map_apply,Pi.basisFun_apply]

@[simp] theorem coord (i : Fin s.n) (x : V) : s.basis.coord i x = s.encode x i := by
  simp [basis,Module.Basis.coord_apply,Module.Basis.map_repr]

theorem dimension : Module.finrank K V = s.n := by
  rw [s.encode.finrank_eq,Module.finrank_pi,Fintype.card_fin]

def functions {I : Type} {n : ℕ} (e : I ≃ Fin n) : Space K (I → K) :=
  ⟨n,LinearEquiv.piCongrLeft' K (fun _ => K) e⟩

def matrices {I J : Type} {n : ℕ} (e : I × J ≃ Fin n) : Space K (Matrix I J K) where
  n := n
  encode :=
    { toFun := fun X i => X (e.symm i).1 (e.symm i).2
      invFun := fun f => Matrix.of fun i j => f (e (i,j))
      left_inv := fun X => by ext; simp
      right_inv := fun f => by ext; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

end Space

/-- A functional interface. Runtime is imposed separately on the very same
function and its representation on the faithful points. -/
structure CoprimeSolver where
  solve : ∀ {p : ℕ} [Fact p.Prime] {G V : Type} [Group G] [DecidableEq G]
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] {v t : ℕ}
    (_D : Acting G v t), p.Coprime (Nat.card G) → Space (ZMod p) V →
    ∀ (a : LinearRight (ZMod p) G V) (x y : V), Fiber {g | a.act g x = y} (v*v)

end GIE
