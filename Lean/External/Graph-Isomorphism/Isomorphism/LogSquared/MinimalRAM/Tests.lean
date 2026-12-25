module

public import Isomorphism.LogSquared.MinimalRAM.All
public import Isomorphism.LogSquared.QuotientRAM.Orders

@[expose] public section

/-! # Charging the chief-position, order and commutativity checks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



variable {α : Type} {Γ : Context α} {n : α → ℕ} {z : ∀ i, Cover (Fin (n i))}

theorem le_test (u : ∀ i, Cover (Fin (n i))) (hn : Num Γ n)
    {s t : ∀ i, List (u i).group}
    (a : PermList Γ (fun i => (s i).map (u i).group.subtype))
    (b : PermList Γ (fun i => (t i).map (u i).group.subtype)) :
    Num Γ (fun i => bit (listGroup (s i) ≤ listGroup (t i))) := by
  apply (a.included b hn).congr
  intro i
  rw [listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective
    (u i).group.subtype_injective]

variable (h : Explicit.Wire.Given Γ z) (j : ∀ i, Index (z i))
    (hj : Num Γ (fun i => (j i).val))
include h hj

theorem fit_bit : Num Γ (fun i => bit (fits (z i) (j i))) := by
  have prop := proposed h j hj
  let t := fun i => proposal (z i) (j i) ++ gens (z i) (j i)
  have a : PermList Γ (fun i => (t i).map (z i).group.subtype) := by
    apply Word.congr (prop.append (listed h _ hj))
    intro i
    simp only [t,List.map_append]
  have b := listed h _ (hj.add (Num.const _ 1))
  apply (bit_and (le_test z h.degree a b) (le_test z h.degree b a)).congr
  intro i
  simp only [t,listGroup_append,level_gens,← le_antisymm_iff]
  rfl

theorem mass_bit : Num Γ (fun i => bit (mass (z i) (j i))) := by
  have a := Orders.list_order z _ h.degree (proposed h j hj)
  have b := Orders.list_order z _ h.degree (listed h _ hj)
  have c := Orders.list_order z _ h.degree h.relations
  have d := Orders.list_order z _ h.degree (listed h _ (hj.add (Num.const _ 1)))
  have u := Binary.mul a b
  have v := Binary.mul c d
  apply (bit_and (Binary.le u v) (Binary.le v u)).congr
  intro i
  simp only [← le_antisymm_iff,level_gens,(z i).denominator_generated]
  rfl

theorem pass_bit : Num Γ (fun i => bit (passes (z i) (j i))) := by
  have a := derived_word h _ (proposed h j hj)
  have b := bit_not (le_test z h.degree a h.relations)
  apply (bit_and (fit_bit h j hj) (bit_and (mass_bit h j hj) b)).congr
  intro i
  rw [(z i).denominator_generated]
  rfl

end GI.LogSquared.MinimalRAM
end
