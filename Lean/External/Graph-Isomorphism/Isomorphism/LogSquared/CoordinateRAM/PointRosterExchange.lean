module

public import Isomorphism.LogSquared.CoordinateRAM.PointRosterPure

@[expose] public section

/-! # Compute pure permutations by applying swaps to the site ranks -/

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
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.Position.Equalizer
namespace RosterRead

abbrev Known (Γ : Formula.Context α) (x : α → PointBoard) (z : ∀ i, (x i).X) :=
  Num Γ (fun i => ((x i).numberAt (z i)).val)

variable {a b c : ∀ i, (x i).X}

theorem equal (ha : Known Γ x a) (hb : Known Γ x b) :
    Num Γ (fun i => bit (a i = b i)) :=
  (bit_eq_num ha hb).congr fun i => congrArg bit (propext
    (Fin.val_inj.trans (Ordered.number (x i).places).injective.eq_iff))

theorem exchange (ha : Known Γ x a) (hb : Known Γ x b) (hc : Known Γ x c) :
    Known Γ x (fun i => Equiv.swap (a i) (b i) (c i)) := by
  apply ((equal hc ha).iteEq (Num.const _ 1) hb
    ((equal hc hb).iteEq (Num.const _ 1) ha hc)).congr
  intro i
  simp only [bit_eq,Equiv.swap_apply_def]
  split_ifs <;> rfl

theorem pureTable (h : Lengths Γ x) (g : ∀ i, (x i).D.lifted.ambient)
    (hg : ∀ i j, (g i).val.base j = 1)
    (outer : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ z : ∀ i, (x (e i)).X, Known Δ (fun i => x (e i)) z →
        Known Δ (fun i => x (e i)) (fun i => (g (e i)).val.outer (z i))) :
    Scan.Table Γ (fun i => (x i).fullAction (g i)) := by
  apply h.table (g := g)
  intro β Δ e inc j k hj hk
  have t := outer inc (fun i => (x (e i)).axis (k i).1)
    (hk.site.congr fun i => (axis_rank (x (e i)) _).symm)
  exact (bit_and (bit_eq_num t hj.site) (bit_eq_num hj.row hk.row)).congr fun i =>
    congrArg bit (propext (pure_test _ _ (hg (e i)) _ _).symm)

end RosterRead
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
