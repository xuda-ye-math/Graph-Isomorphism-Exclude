module

public import GITheory.Algebra.Finite.LinearAction
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Movement in a named position over its original field
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.FiniteAlgebra Module

namespace Movement
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G)

def differences : Submodule E V :=
  Submodule.span E {v | ∃ g ∈ Y, ∃ x, ρ.act g x - x = v}

def fixed : Submodule E V where
  carrier := {x | ∀ g ∈ Y, ρ.act g x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy g hg := by rw [map_add,hx g hg,hy g hg]
  smul_mem' a _ hx g hg := by rw [map_smul,hx g hg]

theorem fixed_iff (x : V) : x ∈ fixed ρ Y ↔ ∀ g ∈ Y, ρ.act g x = x := Iff.rfl

theorem difference {g : G} (hg : g ∈ Y) (x : V) : ρ.act g x - x ∈ differences ρ Y :=
  Submodule.subset_span ⟨g,hg,x,rfl⟩

theorem differences_le (U : Submodule E V) :
    differences ρ Y ≤ U ↔ ∀ g ∈ Y, ∀ x, ρ.act g x - x ∈ U := by
  refine ⟨fun h g hg x => h (difference ρ Y hg x),fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g,hg,x,rfl⟩
  exact h g hg x

def amount := finrank E (differences ρ Y) + finrank E (fixed ρ Y).dualAnnihilator

variable [FiniteDimensional E V]

theorem amount_eq :
    amount ρ Y = finrank E (differences ρ Y) + (finrank E V - finrank E (fixed ρ Y)) := by
  unfold amount
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (fixed ρ Y)
  omega

theorem mono {H : Subgroup G} (h : Y ≤ H) : amount ρ Y ≤ amount ρ H := by
  apply Nat.add_le_add
  · apply Submodule.finrank_mono
    exact (differences_le ρ Y _).mpr fun _ hg => difference ρ H (h hg)
  · apply Submodule.finrank_mono
    exact Submodule.dualAnnihilator_anti
      (show fixed ρ H ≤ fixed ρ Y from fun _ hx g hg => hx g (h hg))

theorem trivial_iff : amount ρ Y = 0 ↔ ∀ g ∈ Y, ∀ v, ρ.act g v = v := by
  rw [amount_eq]
  constructor
  · intro h g hg v
    have he : differences ρ Y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact sub_eq_zero.mp (he ▸ difference ρ Y hg v : ρ.act g v - v ∈ (⊥ : Submodule E V))
  intro h
  have he : differences ρ Y = ⊥ := eq_bot_iff.mpr ((differences_le ρ Y _).mpr
    fun g hg v => sub_eq_zero.mpr (h g hg v))
  have hf : fixed ρ Y = ⊤ := eq_top_iff.mpr fun v _ g hg => h g hg v
  rw [he,hf]
  simp

end Movement

end GI.LogSquared.Positions
end

