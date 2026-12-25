module

public import GIReduce.LogSquared.Tables.Trailing

@[expose] public section

/-!
# Retaining the active block and accounting for every lost coordinate
-/

set_option autoImplicit false
namespace GI.LogSquared.Star.Linear
open Matrix GI.Tables
open scoped MatrixGroups

variable {F : Type} [Field F] {a b n r B : ℕ}

open GI.LogSquared.Models GI.Height.OuterBudget.Projective
variable {m : ℕ}

open GI.LogSquared.Dense
variable {l k : ℕ}

namespace Frame

variable (τ : RightAction SL(m,F) (Fin n)) (i : Fin n) (z : Frame F m)

def embedding := (pad z.left (F := F) (b := z.rest)).comp z.orient.toMonoidHom

def nextAction := τ.comap (z.change.toMonoidHom.comp z.embedding)

theorem retain {P : Block F z.rest k} (h : Supports ((nextAction τ z).stabilizer i) P) :
    Supports (τ.stabilizer i) (join z.surviving P) := by
  intro X
  obtain ⟨g,hg,he⟩ := h X
  refine ⟨z.change (pad z.left (z.orient g)),hg,?_⟩
  rw [surviving_val,he,nested]

theorem price [Finite F] (h : fits τ i z) :
    ((nextAction τ z).stabilizer i).index * Nat.card F^(z.left*z.rest) ≤
      (τ.stabilizer i).index := by
  have hin : z.embedding.range ≤ parabolic F z.left z.rest := by
    rintro _ ⟨x,rfl⟩
    exact pad_inside ⟨z.orient x,rfl⟩
  have h₁ := remaining_index z.embedding _ _ h hin
  have h₂ := Subgroup.index_comap_of_surjective (τ.stabilizer i)
    (show Function.Surjective z.change.toMonoidHom from z.change.surjective)
  exact ((Nat.mul_le_mul_left _ lower).trans h₁).trans_eq h₂

theorem squares : m*m ≤ z.rest*z.rest + z.left*z.rest*3 := by
  have h : z.left ≤ z.rest := z.1.property.2
  calc
    m*m = (z.left+z.rest)*(z.left+z.rest) := by rw [z.sum]
    _ = z.rest*z.rest + z.left*z.rest*2 + z.left*z.left := by ring
    _ ≤ z.rest*z.rest + z.left*z.rest*2 + z.left*z.rest :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
    _ = _ := by ring

end Frame
end GI.LogSquared.Star.Linear
