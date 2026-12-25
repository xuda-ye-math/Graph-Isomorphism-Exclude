module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Factor

@[expose] public section

/-!
# The ordered positions are available from the visible frame

The slot loop invokes the height routine with the local kernel and
the original list of roots. Its inner loop gives both the number of
simple projections and the parity flag for every projection.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary
open GI.RAM.First.Quartic.Inflation.Affine.Height

variable {α : Type} {Γ : Formula.Context α} {x : α → Layers.Input}
    (h : Layers.Given Γ x) (hp : ∀ i, FrameTable.Pointwise (x i).F)
    (o : First.Quartic.Inflation.Affine.Height.Operations)

include h hp o

theorem axes (b : Bool) : Axes Γ (fun i => (x i).F) b := by
  let n := fun i => (x i).F.m
  have h' := lift_given h n
  have hp' := fun z : Σ i, Fin (n i) => hp z.1
  exact ⟨Layers.Visible.slots h.parts.1,
    (factor_data h' hp' o Sigma.snd (Num.finIndex Γ n)).count,
    factor_flag h' hp' o Sigma.snd (Num.finIndex Γ n) b⟩

theorem count (b : Bool) : Num Γ (fun i => (x i).F.positionCount b) := by
  have a := axes h hp o b
  apply (Num.sumFin a.slots
    (f := fun i t => ∑ u : ((x i).F.factors t).Index, bit ((x i).F.axisLate ⟨t,u⟩ = b))
    (Num.sumFin a.factors (f := fun z u => bit ((x z.1).F.axisLate ⟨z.2,u⟩ = b)) a.flag)).congr
  exact fun i => (count_eq (x i).F b).symm

variable (a : ∀ i, (x i).F.Axis)
    (hk : Num Γ (fun i => (a i).1.val)) (ht : Num Γ (fun i => (a i).2.val))

include hk ht

theorem projection :
    Known Γ (fun i => domain (query (x i).F (a i).1))
      (fun i => ((x i).F.filtration (a i).1).roots)
      (fun i => ((x i).F.factors (a i).1).item (a i).2) :=
  select_factor (factor_data h hp o (fun i => (a i).1) hk) (fun i => (a i).2) ht

def model {d : ℕ} {j : Internal d} (F : Frame j) (a : F.Axis) :=
  target ((F.factors a.1).item a.2)

theorem target_data :
    Num Γ (fun i => (model (x i).F (a i)).n) ∧
    Shown Γ (fun i => model (x i).F (a i)) (fun i => (x i).F.atomGens (a i)) := by
  have e := projection h hp o a hk ht
  refine ⟨e.degree, Word.congr e.images ?_⟩
  intro i
  simp only [Frame.atomGens]
  erw [List.map_map]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks
