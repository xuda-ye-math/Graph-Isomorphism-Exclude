module

public import Isomorphism.LogSquared.CoordinateRAM.PointFullRequests

@[expose] public section

/-! # Multiplication in a covering chart depends only on three row numbers -/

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

abbrev Law := ℕ → ℕ → ℕ → Prop

def law {G : Type} [Group G] (l : List G) : Law := fun j k m =>
  l[j]?.getD 1 * l[k]?.getD 1 = l[m]?.getD 1

theorem law_one {G : Type} [Group G] : law [(1 : G)] = fun _ _ _ => True := by
  funext j k m
  have e (i : ℕ) : [(1 : G)][i]?.getD 1 = 1 := by cases i <;> simp
  simp only [law,e,one_mul]

variable (a : PointBoard)

abbrev groupLaw (s : a.Site) : Law := law (a.D.chart (a.shade s)).elements.rows

def atColor (i : a.I) (k : ℕ) : a.D.Base :=
  (a.D.encode i (((a.D.chart i).elements.rows[k]?).getD 1)).val

theorem entry_at (c : a.Cell) : a.entry c = a.atColor (a.shade c.1) c.2.val := by
  have h := c.2.isLt
  simp only [span,locals,ChartNumber.localRows,List.length_map,List.get_eq_getElem] at h
  simp only [entry,liftRow,coverAt,Atlas.atColor,List.get_eq_getElem,List.getElem_map,
    atColor,shade,List.getElem?_eq_getElem h,Option.getD_some]
  rfl

theorem by_numbers (c d f : a.Cell) (hd : a.shade c.1 = a.shade d.1)
    (hf : a.shade c.1 = a.shade f.1) :
    a.entry c * a.entry d = a.entry f ↔ a.groupLaw c.1 c.2.val d.2.val f.2.val := by
  rw [a.entry_at c,a.entry_at d,a.entry_at f,← hd,← hf]
  unfold atColor
  rw [← Subgroup.coe_mul,Subtype.val_inj,← map_mul,(a.D.encode _).injective.eq_iff]
  rfl

def Laws (Γ : Formula.Context α) (x : α → PointBoard) : Prop :=
  ∀ s : ∀ i, (x i).Site, Num Γ (fun i => (s i).val) →
    ∀ j k m : α → ℕ, Num Γ j → Num Γ k → Num Γ m →
      Num Γ (fun i => bit ((x i).groupLaw (s i) (j i) (k i) (m i)))

theorem Laws.mul (h : Laws Γ x) : CoverProduct Γ x := by
  intro c d f hc hd hf ed ef
  apply Num.congr (h _ hc.site _ _ _ hc.row hd.row hf.row)
  intro i
  exact congrArg bit (propext ((x i).by_numbers _ _ _ (ed i) (ef i)).symm)

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
