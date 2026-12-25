module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSelectedAction
public import GITheory.LogSquared.Models.PairedWitness
public import GITheory.LogSquared.Classical.Volume

@[expose] public section

/-!
# An ordinary faithful action bounds the size of a model in another characteristic
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.LogSquared.Models Module Matrix GI.ClassicalGroup
variable {T F E : Type} [Group T] [Field F] [Finite F] [Field E] {m r ℓ : ℕ}

theorem cross_volume [Fact ℓ.Prime] [CharP F ℓ] (hp : (ℓ : E) ≠ 0)
    (h : PairedWitness T F m) {X : Type} [AddCommGroup X] [Module E X]
    [FiniteDimensional E X] (φ : T →* (X ≃ₗ[E] X)) (hφ : Function.Injective φ) :
    Nat.card F ^ m ≤ (finrank E X)^12 := by
  obtain ⟨hm,k,hk,u,hu⟩ := h
  let _ := Fintype.ofFinite F
  let _ := ZMod.algebra F ℓ
  have : NeZero k := ⟨by omega⟩
  let e : Unit ⊕ Fin (2*k-1) ≃ Pair k := Fintype.equivOfCardEq (by
    simp only [Pair,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    omega)
  let v := SpecialLinearGroup.reindex F e
  have hn : (φ.comp u).comp v.toMonoidHom ≠ 1 := by
    intro he
    have hg (g) : u g = 1 := by
      obtain ⟨y,rfl⟩ := v.surjective g
      apply hφ
      rw [map_one]
      exact DFunLike.congr_fun he y
    exact one_ne_zero (shear_central (1 : Matrix (Fin k) (Fin k) F)
      (hu (show shear (1 : Matrix (Fin k) (Fin k) F) ∈ u.ker from hg _)))
  have hc := GI.LogSquared.Classical.Natural.block_volume
    (by rw [Fintype.card_fin]; omega) hp _ hn
  rw [Fintype.card_fin] at hc
  calc
    _ ≤ Nat.card F ^ ((2*k-1+1)*4) := Nat.pow_le_pow_right Nat.card_pos (by omega)
    _ ≤ (finrank E X)^12 := by
      rw [pow_mul, show 12 = 3*4 by rfl, pow_mul (finrank E X)]
      exact Nat.pow_le_pow_left hc _

theorem cross_width [Fact ℓ.Prime] [CharP F ℓ] (hp : (ℓ : E) ≠ 0)
    (h : PairedWitness T F m) (ha : squareAction T E r) :
    m * Nat.clog 2 (Nat.card F) ≤ 48 * Nat.clog 2 (r+2) := by
  obtain ⟨X,_,_,_,φ,hφ,hd⟩ := ha
  apply log_budget (k := 24) (Finite.one_lt_card (α := F))
  apply (cross_volume hp h φ hφ).trans
  rw [show 24 = 2*12 by rfl, pow_mul (r+2)]
  exact Nat.pow_le_pow_left (hd.trans (Nat.pow_le_pow_left (by omega) _)) _

end Passive

end Mixed
end GI.LogSquared.Positions
end

