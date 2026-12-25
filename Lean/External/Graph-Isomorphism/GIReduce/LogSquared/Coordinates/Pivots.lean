module

public import GIReduce.LogSquared.Coordinates.NativeCriterion

@[expose] public section

/-! # Explicit fourth-power pivots in standard coordinate order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native


open GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Classical.Natural GI.LogSquared.Classical
open GI.FiniteAlgebra Module

namespace Pivots
variable (E : Type) [Field E] (n : ℕ)

def unitRows := List.ofFn (Pi.basisFun E (Fin n))

theorem spans : Spans E (unitRows E n) := by
  have he : {x | x ∈ unitRows E n} = Set.range (Pi.basisFun E (Fin n)) := by
    ext
    simp [unitRows,List.mem_ofFn]
  rw [Spans,he]
  exact (Pi.basisFun E (Fin n)).span_eq

def vectors := products E (products E (unitRows E n))

theorem complete : Spans E (vectors E n) := products_span (products_span (spans E n))

theorem length : (vectors E n).length = n ^ 4 := by
  rw [vectors,products_length,products_length,unitRows,List.length_ofFn,← pow_mul]

theorem get (i : Fin n) (j : Fin n) :
    ((unitRows E n)[i.val]'(by rw [unitRows,List.length_ofFn];exact i.isLt)) j =
      if i = j then 1 else 0 := by
  unfold unitRows
  erw [List.getElem_ofFn,Pi.basisFun_apply,Pi.single_apply]
  simp [eq_comm]

end Pivots

end GI.LogSquared.Coordinates.Native
end
