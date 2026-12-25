module

public import Isomorphism.LogSquared.ModelRAM.Laws

@[expose] public section

/-! # Testing nonzero inverses and the exact companion predicate -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

open GI.LogSquared.Models.PowerCode (unitVector testField testField_iff)

variable (hc : Value Γ u c) (s : Supply Γ u)
include hc s

theorem inverse :
    Num Γ (fun i => bit (∀ x, x ≠ 0 → ∃ y, PowerCode.product (c i) x y = unitVector 0)) := by
  apply s.all
  have w := s.next.next
  have g := s.next.any (P := fun z y =>
    PowerCode.product (c z.1) (entry u z) y = unitVector 0)
    ((s.here.up.mul s.next.here hc.up.up w).eq w.one w)
  apply (bit_not (bit_and (bit_not (s.here.eq s.next.zero s.next)) (bit_not g))).congr
  intro i
  apply congrArg bit
  exact propext (by simp only [not_and,not_not,ne_eq])

theorem field_test :
    Num Γ (fun i => bit (testField (c i) = true)) := by
  apply (bit_and (bit_and (bit_and (bit_and (assoc hc s) (comm hc s))
    (identity hc s)) (distrib hc s)) (inverse hc s)).congr
  intro i
  apply congrArg bit
  apply propext
  rw [testField_iff]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩ => ⟨a,b,d,e,f⟩,
    fun h => ⟨⟨⟨⟨h.assoc,h.comm⟩,h.identity⟩,h.distrib⟩,h.inverse⟩⟩

end GI.LogSquared.Wide.Wire.ModelPlay
end
