module

public import Isomorphism.First.Quartic.Ordinary.RowLinks.Select
public import Isomorphism.First.Quartic.Ordinary.RowBall.Parts
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# Computing the relation of selected late rows

For a selected row, the class comparison tests centralization only
against the null subgroup of the other row. This differs from the
earlier selection test, which also used the other residual generators.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.LateSide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height GI.RAM.Quartic.Focus
open GI.Faithful GI.Height.Alignment

variable (r : LateSide)

theorem centralizes (a c : r.Row) :
    listGroup (NormalList.commutators (r.retained a) (r.nulls c)) ≤ listGroup (r.nulls a) ↔
      (r.nulls c).all (Copies.centralizes r.p.x.P r.flags r.residuals a) = true := by
  rw [show listGroup (r.nulls a) = r.p.x.P.original.null a from
    r.x.source.nulls_eq r.A a,List.all_eq_true]
  simp only [Copies.centralizes,List.all_eq_true,Copies.fixes_iff]
  change Subgroup.closure _ ≤ _ ↔ _
  erw [Subgroup.closure_le]
  constructor
  · intro h x hx y hy
    exact h (List.mem_flatMap.mpr ⟨y,hy,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  intro h z hz
  obtain ⟨y,hy,hu⟩ := List.mem_flatMap.mp (show z ∈ NormalList.commutators _ _ from hz)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact h x hx y hy

namespace Given

variable {α : Type} {Γ : Formula.Context α} {r : α → LateSide} (h : Given Γ r)
    (a c : ∀ i, (r i).Row) (ha : Num Γ (fun i => (a i).val)) (hc : Num Γ (fun i => (c i).val))
include h

theorem weaken {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Given Δ (fun b => r (e b)) :=
  ⟨h.measured.weaken inc,h.panel.weaken inc⟩

include ha hc

theorem central :
    Num Γ (fun i => bit (((r i).nulls (c i)).all
      (Copies.centralizes (r i).p.x.P (r i).flags (r i).residuals (a i)) = true)) := by
  have v := h.retained Layers.heightOperations a ha
  have hn := h.panel.degree
  apply ((v.commutators (h.nulls c hc) hn).included (h.nulls a ha) hn).congr
  intro i
  rw [← Atom.Grow.commutators_map,listGroup_map,listGroup_map,
    Subgroup.map_le_map_iff_of_injective (r i).p.onKernel.faithful]
  exact congrArg bit (propext ((r i).centralizes (a i) (c i)))

theorem same :
    Num Γ (fun i => bit ((r i).x.source.lateClass (r i).A (a i) (c i) = true)) := by
  have he := sameIndex (i := a) (j := c) ha hc
  apply (anyBit he (bit_and (h.select Layers.heightOperations a ha)
    (h.central a c ha hc))).congr
  intro i
  simp only [GI.Faithful.Ordinary.Frame.RowSource.lateClass,Copies.sameClass,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  rfl

end Given
end GI.Quartic.OrdinaryRAM.Regular.Rows.LateSide

