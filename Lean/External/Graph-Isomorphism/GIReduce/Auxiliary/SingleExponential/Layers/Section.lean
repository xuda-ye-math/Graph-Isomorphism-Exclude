module

public import GIReduce.Auxiliary.SingleExponential.Projection.Choice
public import GITheory.Auxiliary.SingleExponential.Layers.Fibre

@[expose] public section

/-!
# A section preserving the ordered input lifts

On each displayed generator the matrix is already known. This fixes
the section even with repeated entries. Away from that list only the
label matters. The physical calculation reads just the list, and the
fibre lemma makes the equation independent of the extension.
-/

noncomputable section
set_option autoImplicit false
namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite Recursion

variable {F V A B : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s : ℕ}
    (P : Pair F K V A B) (p : Parts K s I) (d : Finset I)
    (l : List K) (hl : listGroup l = ⊤)

def picked (g : K) : (displayed P p d l hl).group := by
  classical
  exact if h : g ∈ l then
    ⟨(p.mask d g,rowUnit (P.D.action.act (p.mask d g).val)),
      Subgroup.subset_closure (List.mem_map.mpr ⟨g,h,rfl⟩)⟩
  else ((displayed P p d l hl).onto (p.mask d g)).choose

theorem picked_label (g : K) :
    (displayed P p d l hl).label (picked P p d l hl g) = p.mask d g := by
  unfold picked
  split
  · rfl
  exact ((displayed P p d l hl).onto (p.mask d g)).choose_spec

theorem picked_action {g : K} (hg : g ∈ l) :
    (displayed P p d l hl).action (picked P p d l hl g) =
      rowUnit (P.D.action.act (p.mask d g).val) := by
  rw [picked,dite_eq_left hg]
  rfl

theorem picked_order : l.map (picked P p d l hl) = (displayed P p d l hl).list := by
  apply List.map_injective_iff.mpr (displayed P p d l hl).group.subtype_injective
  rw [List.map_map,Lifts.ordered]
  apply List.map_congr_left
  intro g hg
  rw [Function.comp_apply,picked,dite_eq_left hg]
  rfl

def pairAt (g : K) : (split P p d l hl).L.group × (split P p d l hl).R.group :=
  (picked P p d l hl g,picked P p dᶜ l hl g)

theorem pair_label (g : K) : (split P p d l hl).relabel (pairAt P p d l hl g) = g := by
  change ((displayed P p d l hl).label (picked P p d l hl g)).val *
    ((displayed P p dᶜ l hl).label (picked P p dᶜ l hl g)).val = g
  rw [picked_label,picked_label,p.split_mul]

end GI.Auxiliary.SingleExponential.Model
