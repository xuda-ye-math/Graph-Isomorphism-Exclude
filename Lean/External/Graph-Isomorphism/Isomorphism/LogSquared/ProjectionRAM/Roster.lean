module

public import Isomorphism.LogSquared.ProjectionRAM.Tag

@[expose] public section

/-! # A short orbit inside the full system of numbered tags -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Simple GI.Tables GI.Tables.Label GI.Tables.Label.Columns
open GI.Tables.Fixed GI.Tables.Fixed.Joint GI.Faithful.Layer
namespace Tags
variable {D a : ℕ} {J : TopBase D} {B U : Slice J} (w : PerfectStep B U)
    (v : w.context.Seed)

abbrev letters :=
  letI := v.number.decidableEq
  letI := ChiefStep.section_normal (B := B.group) (U := U.group)
  Factors.points (conjugation v.split) (Sparse.marker v.number)
    (Sparse.nontrivial v.number) v.number

def orbit (i : Fin v.order) :=
  Roster.orbit (letters w v) (B.cover.generators.map B.cover.project)
    B.cover.generators_project (tag ⟨0,v.positive⟩ i)

def Short (i : Fin v.order) : Prop :=
  i.val ≠ 0 ∧ (orbit w v i).points.length ≤ v.reps.length * D^ShortClass.degreePower

theorem changed (y : v.T) (hy : y ≠ 1) :
    (orbit w v (v.number y)).points.length ≤ v.reps.length * (ShortClass.orbit y).ncard ∧
      (orbit w v (v.number y)).action.toPerm.ker =
        Subgroup.centralizer (B.factor U : Set B.cover.denote) := by
  let _ := v.number.decidableEq
  let _ := ChiefStep.section_normal (B := B.group) (U := U.group)
  have h := same (conjugation v.split) (Sparse.marker v.number) y
    (Sparse.nontrivial v.number) hy v.number
  unfold orbit letters
  rw [h]
  exact ⟨ShortClass.size_orbit _ _ hy v.number ⟨0,v.positive⟩ _ B.cover.generators_project,
    ShortClass.kernel v.split y hy v.number ⟨0,v.positive⟩ _ B.cover.generators_project
      w.chief.section_minimal⟩

theorem exists_short (main : GI.CFSG) : ∃ i, Short w v i := by
  let _ := v.number.decidableEq
  let y := ShortClass.choose (Chief.table w v) (Sparse.marker v.number) (Chief.table w v)
  have ht : y ≠ 1 := ShortClass.valid _ (Sparse.nontrivial v.number) _
  have hx := ShortClass.selected (Chief.table w v) main (w.embeds_seed v)
    (Chief.full w v) (Sparse.marker v.number)
  refine ⟨v.number y,fun h => ht (v.number.injective (Fin.ext (h.trans (zero w v).symm))),?_⟩
  exact (changed w v y ht).1.trans (Nat.mul_le_mul_left _ hx)

end Tags

end GI.LogSquared.ProjectionRAM
end
