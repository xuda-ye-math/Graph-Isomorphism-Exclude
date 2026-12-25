module

public import GIReduce.LogSquared.Positions.TreePassiveRoundCentral

@[expose] public section

/-!
# List the paired group by filtering the two cover tables
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

abbrev Paired.firstTable : Fintype D.H :=
  Fintype.ofList D.elements.rows D.elements.all

abbrev Paired.secondTable : Fintype D.model.cover.G :=
  Fintype.ofList D.model.cover.elements.rows D.model.cover.elements.all

variable [DecidableEq T]

abbrev Paired.admit : DecidablePred (· ∈ D.position) :=
  fun x => inferInstanceAs (Decidable (D.q x.1 = D.model.cover.project x.2))

abbrev Paired.table : Fintype D.position :=
  letI := D.firstTable
  letI := D.secondTable
  letI := D.admit
  inferInstanceAs (Fintype {x // x ∈ D.position})

omit [DecidableEq T] in
theorem Paired.table_cost :
    D.elements.rows.length * D.model.cover.elements.rows.length =
      Nat.card T * Nat.card D.position := by
  let _ := D.firstTable
  let _ := D.secondTable
  rw [D.elements.length,D.model.cover.elements.length,D.card,
    ← D.q.ker.card_mul_index,index_ker,MonoidHom.range_eq_top.mpr D.onto,
    Nat.card_congr (topEquiv.toEquiv)]
  ring

omit [DecidableEq T] in
theorem Paired.orderBound {k : ℕ}
    (h : Nat.card D.q.ker ≤ Nat.card D.model.field ^ (D.model.dimension*k)) :
    Nat.card D.position ≤ Nat.card T ^ (64*(k+1)) := by
  let _ := D.secondTable
  have hd := D.model.sizes.dimension
  have hk : Nat.card D.q.ker ≤ (Nat.card T ^ 64)^k := by
    apply le_trans _ (Nat.pow_le_pow_left D.model.sizes.matrices k)
    rw [← pow_mul]
    exact h.trans (Nat.pow_le_pow_right Nat.card_pos
      (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ (by omega))))
  have ht := D.model.length
  rw [D.model.cover.elements.length] at ht
  rw [D.card,pow_mul,pow_succ]
  exact Nat.mul_le_mul hk ht

end Passive

end Mixed
end GI.LogSquared.Positions
end

