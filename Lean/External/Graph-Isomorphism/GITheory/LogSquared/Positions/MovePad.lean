module

public import GITheory.LogSquared.Positions.MoveDiagonal

@[expose] public section

/-!
# A spare coordinate makes the whole packet subgroup faithful
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Pack
open Matrix Equiv GI.ClassicalGroup
open scoped MatrixGroups
variable {F E T : Type} [Field F] [Field E] [Group T] {r n : ℕ}

def pad (t : ℕ) :
    SpecialLinearGroup (Rows r) F →* SpecialLinearGroup (Rows r ⊕ Fin t) F :=
  MonoidHom.mk' (fun g => ⟨fromBlocks g.val 0 0 1, by
    rw [det_fromBlocks_zero₂₁,g.property,det_one,mul_one]⟩) (by
      intro x y
      apply Subtype.ext
      change fromBlocks (x*y).val 0 0 (1 : Matrix (Fin t) (Fin t) F) =
        fromBlocks x.val 0 0 1 * fromBlocks y.val 0 0 1
      simp [fromBlocks_multiply])

theorem trim {t : ℕ} (ht : 0 < t)
    (p : SpecialLinearGroup (Rows r ⊕ Fin t) F →* T) (hp : p.ker ≤ center _) :
    Injective (p.comp (pad t)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  let i : Rows r ⊕ Fin t := Sum.inr ⟨0,ht⟩
  have h := SpecialLinearGroup.scalar_eq_self_of_mem_center (hp (show pad t x ∈ p.ker from hx)) i
  have hi : (pad t x).val i i = 1 := by
    change (1 : Matrix (Fin t) (Fin t) F) ⟨0,ht⟩ ⟨0,ht⟩ = 1
    simp
  rw [hi,map_one] at h
  apply Subtype.ext
  have h' : fromBlocks x.val 0 0 (1 : Matrix (Fin t) (Fin t) F) =
      fromBlocks 1 0 0 (1 : Matrix (Fin t) (Fin t) F) := by
    rw [fromBlocks_one]
    exact h.symm
  exact (fromBlocks_inj.mp h').1

theorem pack_injective (p : SL(n,F) →* T) (hp : p.ker ≤ center _) (h : 4*r < n) :
    ∃ u : SpecialLinearGroup (Rows r) F →* T, Injective u := by
  let e : (Rows r ⊕ Fin (n-4*r)) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Rows,Four,Pair,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    omega)
  let w := SpecialLinearGroup.reindex F e
  exact ⟨_,trim (by omega : 0 < n-4*r) (p.comp w.toMonoidHom)
    (Models.pull_center p hp _ w.injective)⟩

end Pack
end Movement

end GI.LogSquared.Positions
end

