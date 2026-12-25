module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutCriterion

@[expose] public section

/-! # Test membership in the combined heavy and selected light region -/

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

open GI.Position.Equalizer GI.Position.Batches GI.LogSquared.Positions.Mixed.Chart
open GI.RAM.First.Quartic.LabelScheme GI.RAM.QuarticProjection
open GI.RAM.First.Affine.Chart
attribute [local instance] pointType ambientEq
namespace CutRow
variable {b : α → CutRow}

abbrev field (v : CutRow) := region v.k.val
abbrev atPlace (v : CutRow) := Ordered.slot v.a.places

theorem field_iff (v : CutRow) (k : v.a.Place) :
    v.atPlace k ∈ v.field ↔ ∀ j : Fin v.a.lightDeck.n,
      (v.a.numberAt (v.a.lightDeck.slot j).val).val = k.val → j ∈ v.a.lightDeck.image v.k.val := by
  rw [field,region,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  constructor
  · intro h j he
    erw [Cover.Board.member]
    have e := Fin.ext he
    have eq : (v.a.lightDeck.slot j).val = v.atPlace k :=
      (Ordered.number v.a.places).injective (e.trans ((Ordered.number v.a.places).apply_symm_apply k).symm)
    let y : v.a.LightSite := v.a.lightDeck.slot j
    have hp : v.a.w (v.a.A.color (v.atPlace k)) < Nat.clog 2 (v.a.u+2) := eq ▸ y.property
    erw [show v.a.lightDeck.slot j = ⟨v.atPlace k,hp⟩ from Subtype.ext eq]
    exact h hp
  intro h w
  let y : v.a.LightSite := ⟨v.atPlace k,w⟩
  have he : v.a.lightDeck.slot (v.a.lightAt y) = y := v.a.lightDeck.rank.symm_apply_apply y
  have q := h (v.a.lightAt y) (by
    rw [he]
    exact congrArg Fin.val ((Ordered.number v.a.places).apply_symm_apply k))
  erw [Cover.Board.member,he] at q
  exact q

theorem Display.fieldBit (h : Display Γ b) (k : ∀ i, (b i).a.Place)
    (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit ((b i).atPlace (k i) ∈ (b i).field)) := by
  let n := fun i => (b i).a.lightDeck.n
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have idx : Num (Γ.bindFin n) (fun z =>
      ((b z.1).a.lightAt ((b z.1).a.lightDeck.slot z.2)).val) :=
    (Num.finIndex Γ n).congr fun z => congrArg Fin.val
      ((b z.1).a.lightDeck.rank.apply_symm_apply z.2).symm
  have q := bit_eq_num ((h.names.pull inc).unfilter
    (fun z => (b z.1).a.lightDeck.slot z.2) idx) (hk.liftFin n)
  have t := bit_not (bit_and q (bit_not (Cover.Shown.bits h.mask)))
  apply (bit_forall (q := fun i j => ¬(((b i).a.numberAt ((b i).a.lightDeck.slot j).val).val =
    (k i).val ∧ j ∉ (b i).a.lightDeck.image (b i).k.val)) (Cover.Shown.size h.mask) t).congr
  intro i
  apply congrArg bit
  rw [field_iff]
  simp only [not_and,not_not]

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
