module

public import GITheory.Group.Geck.Entries

@[expose] public section

/-!
# Reading a Geck root operator one row at a time

Both formulas are actual matrix-vector products over the target field.
-/

noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} (i : b.support) (E : Type*) [Field E]
open Matrix
open scoped Classical
variable [Fintype ι]
variable {E}

def raise (x : Index b → E) : Index b → E :=
  (GeckConstruction.e i).map (Int.castRingHom E) *ᵥ x

def lower (x : Index b → E) : Index b → E :=
  (GeckConstruction.f i).map (Int.castRingHom E) *ᵥ x

private theorem single (v : ι → E) (k : ι) (p : Prop) [Decidable p] :
    (∑ j, (Int.castRingHom E (if p ∧ j = k then 1 else 0)) * v j) =
      if p then v k else 0 := by
  by_cases hp : p <;> simp [hp,ite_mul]

theorem raise_left (x : Index b → E) (j : b.support) :
    raise i x (.inl j) = if j = i then x (.inr (P.reflectionPerm i i)) else 0 := by
  simp only [raise,mulVec_apply,dotProduct,Fintype.sum_sum_type,Matrix.row_apply,
    Matrix.map_apply,GeckConstruction.e,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.zero_apply,
    of_apply,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  exact single (fun k => x (.inr k)) (P.reflectionPerm i i) (j = i)

theorem lower_left (x : Index b → E) (j : b.support) :
    lower i x (.inl j) = if j = i then x (.inr i) else 0 := by
  simp only [lower,mulVec_apply,dotProduct,Fintype.sum_sum_type,Matrix.row_apply,
    Matrix.map_apply,GeckConstruction.f,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.zero_apply,
    of_apply,map_zero,zero_mul,Finset.sum_const_zero,zero_add]
  exact single (fun k => x (.inr k)) i (j = i)

variable {i} (h : Long P i)
include h

theorem raise_right (x : Index b → E) (k : ι) :
    raise i x (.inr k) =
      (if k = i.val then 2*x (.inl i) + cartan i E (read i x).2.1 else 0) +
      (if P.pairing k i = 1 then x (.inr (P.reflectionPerm i k)) else 0) := by
  simp only [raise,mulVec_apply,dotProduct,Fintype.sum_sum_type,Matrix.row_apply,
    Matrix.map_apply,e_entry h]
  congr 1
  · by_cases hk : k = i.val
    · simpa [GeckConstruction.e,hk] using cartan_split i x
    · simp [GeckConstruction.e,hk]
  · exact single (fun j => x (.inr j)) _ _

theorem lower_right (x : Index b → E) (k : ι) :
    lower i x (.inr k) =
      (if k = P.reflectionPerm i i then 2*x (.inl i) + cartan i E (read i x).2.1 else 0) +
      (if P.pairing k i = -1 then x (.inr (P.reflectionPerm i k)) else 0) := by
  simp only [lower,mulVec_apply,dotProduct,Fintype.sum_sum_type,Matrix.row_apply,
    Matrix.map_apply,f_entry h]
  congr 1
  · by_cases hk : k = P.reflectionPerm i i
    · simpa [GeckConstruction.f,hk] using cartan_split i x
    · simp [GeckConstruction.f,hk]
  · exact single (fun j => x (.inr j)) _ _

end GI.Geck
end
