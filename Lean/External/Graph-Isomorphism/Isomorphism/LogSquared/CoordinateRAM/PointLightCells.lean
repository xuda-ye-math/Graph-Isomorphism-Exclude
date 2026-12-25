module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightPadding

@[expose] public section

/-! # Read every padded cell from comparisons of two short sets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.LogSquared.Positions.Mixed (limit level)
open scoped _root_.Classical
attribute [local instance] pointType ambientEq

def CellReader (Γ : Formula.Context α) (x : α → PointBoard) (r : α → ℕ)
    (c : ∀ i, (x i).Batches (r i)) : Prop :=
  ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k j : ∀ i, Short (x (e i)).A (x (e i)).w (x (e i)).u (r (e i)),
      LightMask Δ (fun i => x (e i)) (fun i => (k i).val) →
      LightMask Δ (fun i => x (e i)) (fun i => (j i).val) →
      Word Δ (fun i => Solvable.reply (x (e i)).stabilizerAction (c (e i) (k i) (j i)))

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    (L : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p)
    (c : ∀ i, (x i).Batches (r i))
    (p : Num Γ (fun i => limit (r i) (level (x i).u)))
    (h : SubsetPlay.Input Γ (fun i => (x i).lightTask (L i)))

include p h in
theorem paddedCells (w : CellReader Γ x r c) :
    SubsetPlay.Available Γ (fun i => (x i).lightTask (L i))
      (fun i => (x i).paddedLight (L i) (c i)) := by
  intro β Δ e v he k j hk hj
  have inc : Inclusion Γ Δ e := ⟨v,he⟩
  let A := fun i => (x (e i)).allowed (r (e i)) (k i)
  let D := fun i => (x (e i)).allowed (r (e i)) (j i)
  have l : Num Δ (fun i => bit (A i)) := readShort (p.weaken inc) hk
  have t : Num Δ (fun i => bit (D i)) := readShort (p.weaken inc) hj
  let P := fun i => A i ∧ D i
  apply cases_word (P := P) (bit_and l t)
  · let z := @Subtype.val β P
    have iz : Inclusion Γ (Δ.reindex z) (e ∘ z) := ⟨v,fun b i => he b (z i)⟩
    have got := w iz (fun i => ⟨k (z i),i.property.1⟩) (fun i => ⟨j (z i),i.property.2⟩)
      (hk.reindex z) (hj.reindex z)
    apply got.congr
    intro i
    exact congrArg (Solvable.reply (x (e (z i))).stabilizerAction)
      ((x (e (z i))).small_pair _ _ _ _ i.property.1 i.property.2).symm
  let z := @Subtype.val β (fun i => ¬P i)
  let N := fun i => ¬A i ∧ ¬D i
  have both : Num Δ (fun i => bit (N i)) := bit_and (bit_not l) (bit_not t)
  have all := (h.pull (Δ := Δ) e v he).roots
  apply (Word.iteEq (both.reindex z) (Num.const _ 1) (all.reindex z) (Word.bit _ false)).congr
  intro i
  let y := x (e (z i))
  change _ = Solvable.reply y.stabilizerAction (y.paddedLight (L (e (z i))) (c (e (z i))) (k (z i)) (j (z i)))
  rw [spare_pair _ _ _ _ _ i.property]
  simp only [Function.comp_apply]
  by_cases ht : N (z i)
  · rw [ite_eq_left (bit_true ht),ite_eq_left ht]
    rfl
  · rw [ite_eq_right (mt (bit_eq _).mp ht),ite_eq_right ht]
    rfl

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
