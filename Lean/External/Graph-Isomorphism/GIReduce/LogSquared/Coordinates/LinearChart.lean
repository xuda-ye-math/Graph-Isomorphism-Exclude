module

public import GITheory.LogSquared.Models.NaturalCover

@[expose] public section

/-!
# A listed linear group projecting onto one local group
-/

namespace GI.LogSquared.Coordinates


open GI.LogSquared.Models
open scoped MatrixGroups

structure LinearChart (T : Type) [Group T] (w : ℕ) where
  F : Type
  [field : Field F]
  [finiteF : Fintype F]
  [eqF : DecidableEq F]
  I : Type
  [finiteI : Fintype I]
  [eqI : DecidableEq I]
  vectors : CoverTable (I → F)
  weight : Nat.card I * Nat.clog 2 (Nat.card F) = w
  G : Type
  [group : Group G]
  [eqG : DecidableEq G]
  elements : CoverTable G
  matrix : G →* GL I F
  faithful : Function.Injective matrix
  project : G →* T
  onto : Function.Surjective project
  scalar : ∀ g ∈ project.ker, ∃ c : F, Matrix.scalar I c = (matrix g).val

attribute [instance] LinearChart.field LinearChart.finiteF LinearChart.eqF
  LinearChart.finiteI LinearChart.eqI LinearChart.group LinearChart.eqG

namespace LinearChart

variable {T U : Type} [Group T] [Group U] {p w : ℕ}

def rename (D : LinearChart T w) (e : T ≃* U) : LinearChart U w where
  F := D.F
  I := D.I
  vectors := D.vectors
  weight := D.weight
  G := D.G
  elements := D.elements
  matrix := D.matrix
  faithful := D.faithful
  project := e.toMonoidHom.comp D.project
  onto := e.surjective.comp D.onto
  scalar g hg := D.scalar g (MonoidHom.mem_ker.mpr (e.injective
    ((MonoidHom.mem_ker.mp hg).trans (map_one e).symm)))

def natural (D : NaturalCover T p w) : LinearChart T w where
  F := D.field
  I := D.cover.I
  vectors := D.vectors
  weight := by rw [D.cover.dimension,D.cost]
  G := D.cover.G
  elements := D.cover.elements
  matrix := D.cover.matrix
  faithful := D.cover.faithful
  project := D.cover.project
  onto := D.cover.onto
  scalar := D.cover.scalar

theorem matrix_budget {m q : ℕ} :
    q ^ (m*m) ≤ 2^((m * Nat.clog 2 q)^2) := by
  refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) q) _).trans ?_
  rw [← pow_mul,mul_pow,← sq m,mul_comm]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))

theorem sizes (D : LinearChart T w) :
    D.elements.rows.length ≤ 2^(w^2) ∧ Nat.card T ≤ D.elements.rows.length := by
  let _ := Fintype.ofList D.elements.rows D.elements.all
  rw [D.elements.length]
  refine ⟨?_,Nat.card_le_card_of_surjective D.project D.onto⟩
  have h := Nat.card_le_card_of_injective (fun g : D.G => (D.matrix g).val)
    (fun _ _ he => D.faithful (Units.ext he))
  rw [Matrix.card_matrix] at h
  have hm := matrix_budget (m := Nat.card D.I) (q := Nat.card D.F)
  rw [D.weight] at hm
  exact h.trans hm

end LinearChart
end GI.LogSquared.Coordinates

