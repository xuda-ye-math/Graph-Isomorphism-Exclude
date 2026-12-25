module

public import GIReduce.Auxiliary.SingleExponential.Operators.Assembly
public import GIReduce.Table.Entries

@[expose] public section

/-!
# From stabilizer replies to a compatible table

Conjugate the generators by the inverse source transporter. Apply both
transporters to the representative. Ternary closure at every matching
pair of endpoints follows from the chart's transport law.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators.Centers

open GI.FiniteAlgebra.Transport GI.FiniteAlgebra.Dispatch GI.Position.BudgetTest
open GI.Auxiliary.Normalization GI.Position.Batches

variable {G H : Type} [Group G] [Group H]
variable {u : ℕ} {ρ : RightAction G (Fin u)}
    {K C V : Type} [Field K] [Ring C] [Algebra K C] [AddCommGroup V] [Module K V]

section

variable (o : Fin u) (t : Fin u → G) (ht : ∀ i, ρ.act o (t i) = i)
    {B : Coefficients K (ρ.stabilizer o) C} {P : Anchor B V} (Q : Question P)
    (x y : Fin u → V) (i j : Fin u)

def conjugate (ρ : RightAction G (Fin u)) (o : Fin u) (z : G) : ρ.stabilizer o →* G :=
  (MulAut.conj z⁻¹).toMonoidHom.comp (ρ.stabilizer o).subtype

theorem shifted (g : ρ.stabilizer o) :
    conjugate ρ o (t i) g * ((t i)⁻¹ * t j) = Chart.transfer o t i j g := by
  simp [conjugate,Chart.transfer,mul_assoc]

def translate [Finite G] (r : Output (Q.solutions (x i) (y j))) :
    Output ((Chart.centered o t ht).table Q x y i j) where
  answer := Result.shift (conjugate ρ o (t i)) ((t i)⁻¹ * t j) r.answer
  exact := by
    rw [Result.shift_exact,r.exact]
    ext g
    rw [Chart.entry,Set.mem_image]
    simp only [shifted]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨e,h⟩ := (Chart.transfer_iff o t ht i j _ a).mpr rfl
      exact ⟨e,h.symm ▸ ha⟩
    rintro ⟨e,h⟩
    exact ⟨_,h,((Chart.transfer_iff o t ht i j _ _).mp ⟨e,rfl⟩).symm⟩
  short := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [List.length_map]
    exact (r.short _ ha).trans (Subgroup.card_le_card_group _)

end

section

variable {B : Coefficients K H C} {P : Anchor B V} (A : Chart ρ H) (Q : Question P)
    (x y : Fin u → V) (r : ∀ i j, Output (A.table Q x y i j))

theorem entries :
    Tables.entries (fun i j => (r i j).answer) = A.table Q x y :=
  funext fun i => funext fun j => (r i j).exact

def input : Tables.Input G where
  rows := u
  action := ρ
  cell i j := (r i j).answer
  compatible := (entries A Q x y r).symm ▸ A.compatible Q x y

theorem solutions : (input A Q x y r).solutions = A.joint Q x y := by
  change Matches ρ (Tables.entries (fun i j => (r i j).answer)) = _
  rw [entries]

end

end GI.Auxiliary.SingleExponential.Operators.Centers
