module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutNumbered
public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal

@[expose] public section

/-! # Compute the complementary size and masked permutation from equality of colors -/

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

structure Colors (Γ : Formula.Context α) (x : α → PointBoard) : Prop where
  marked : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ k : ∀ i, (x (e i)).Place, Num Δ (fun i => (k i).val) →
      Num Δ (fun i => bit ((x (e i)).A.letter ((x (e i)).A.color
        (Ordered.slot (x (e i)).places (k i)))))
  same : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j k : ∀ i, (x (e i)).Place, Num Δ (fun i => (j i).val) →
      Num Δ (fun i => (k i).val) →
      (∀ i, (x (e i)).A.letter ((x (e i)).A.color (Ordered.slot (x (e i)).places (k i)))) →
      Num Δ (fun i => bit
        ((x (e i)).A.color (Ordered.slot (x (e i)).places (j i)) =
          (x (e i)).A.color (Ordered.slot (x (e i)).places (k i))))

namespace Display
variable (h : Display Γ b) (c : Colors Γ (fun i => (b i).a))
    (k : ∀ i, (b i).a.Place) (hk : Num Γ (fun i => (k i).val))

variable (hl : ∀ i, (b i).letter (k i))
include h c hk hl

theorem countRest : Num Γ (fun i => ((b i).rest (k i)).card) := by
  let n := fun i => Fintype.card (b i).a.X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have j := Num.finIndex Γ n
  have f := (h.pull inc).fieldBit Sigma.snd j
  have t := c.same inc Sigma.snd (fun z => k z.1) j (hk.liftFin n) (fun z => hl z.1)
  apply SetWord.card
  apply SetWord.make h.names.toLengths.places
  exact (bit_and t (bit_not f)).congr fun z =>
    congrArg bit (propext ((b z.1).rest_iff (k z.1) z.2).symm)

theorem maskTable (g : ∀ i, (b i).stab)
    (hg : Scan.Table Γ (fun i => (b i).turnAt (g i))) :
    Scan.Table Γ (fun i => (b i).masked (k i) (g i)) := by
  let n := fun i => Fintype.card (b i).a.X
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have j := Num.finIndex Γ n
  have f := (h.pull inc).fieldBit Sigma.snd j
  have t := c.same inc Sigma.snd (fun z => k z.1) j (hk.liftFin n) (fun z => hl z.1)
  apply Scan.table h.names.toLengths.places
  apply ((bit_and f t).iteEq (Num.const _ 1) ((hg.liftFin n).apply (j := Sigma.snd) j) j).congr
  intro z
  rw [masked_apply]
  simp only [bit_eq,Function.comp_apply]
  split
  · rename_i hy
    erw [ite_eq_left hy]
  rename_i hy
  erw [ite_eq_right hy]

end Display

end CutRow

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
