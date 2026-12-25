module

public import GITheory.LogSquared.Models.Sizes

@[expose] public section

/-!
# Linear and symplectic embeddings for the two size tests
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {k n m : ℕ}

def extendBy (t : ℕ) :
    SpecialLinearGroup (Pair k) F →* SpecialLinearGroup (Pair k ⊕ Fin t) F :=
  MonoidHom.mk' (fun g => ⟨fromBlocks g.val 0 0 1, by
    rw [det_fromBlocks_zero₂₁, g.property, det_one, mul_one]⟩) (by
    intro x y
    apply Subtype.ext
    change fromBlocks (x*y).val 0 0 (1 : Matrix (Fin t) (Fin t) F) =
      fromBlocks x.val 0 0 1 * fromBlocks y.val 0 0 1
    simp [fromBlocks_multiply])

theorem extend_injective (t : ℕ) :
    Function.Injective (extendBy (F := F) (k := k) t) := by
  intro x y he
  exact Subtype.ext (fromBlocks_inj.mp (congrArg Subtype.val he)).1

theorem pad (F : Type) [Field F] (h : 2*k ≤ n) :
    ∃ f : SpecialLinearGroup (Pair k) F →* SL(n,F), Function.Injective f := by
  let e : (Pair k ⊕ Fin (n-2*k)) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Pair, Fintype.card_sum, Fintype.card_fin]; omega)
  let w := SpecialLinearGroup.reindex F e
  exact ⟨w.toMonoidHom.comp (extendBy _), w.injective.comp (extend_injective _)⟩

def diagonalSp : SL(n,F) →* symplecticGroup (Fin n) F :=
  MonoidHom.mk' (fun g => ⟨fromBlocks g.val 0 0 (g⁻¹).valᵀ, by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp [← transpose_mul, adjugate_mul, g.property]⟩) (by
    intro x y
    apply Subtype.ext
    change fromBlocks (x*y).val 0 0 ((x*y)⁻¹).valᵀ =
      fromBlocks x.val 0 0 (x⁻¹).valᵀ * fromBlocks y.val 0 0 (y⁻¹).valᵀ
    simp [fromBlocks_multiply, transpose_mul])

theorem diagonal_injective :
    Function.Injective (diagonalSp (n := n) (F := F)) := by
  intro x y he
  exact Subtype.ext (fromBlocks_inj.mp (congrArg Subtype.val he)).1

theorem from_linear [Finite T] [Nontrivial T] [Finite F]
    (hm : 20 ≤ m) (hn : m ≤ 2*n)
    (p : SL(n,F) →* T) (hp : p.ker ≤ Subgroup.center _) : Sizes T F m := by
  obtain ⟨u, hu⟩ := pad F (show 2*(n/2) ≤ n by omega)
  exact from_block hm (by omega : m ≤ 8*(n/2)) (p.comp u) (pull_center p hp u hu)

end GI.LogSquared.Models

