module

public import Isomorphism.LogSquared.ProjectionRAM.Roster

@[expose] public section

/-! # Finding the first short tag preserves the full centralizer kernel -/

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

variable (main : GI.CFSG)

def pick (main : GI.CFSG) : {i : Fin v.order // Short w v i ∧ ∀ r : Fin v.order, r.val < i.val → ¬Short w v r} := by
  classical
  let L := Finset.univ.filter (Short w v)
  have h : L.Nonempty := by
    obtain ⟨i,hi⟩ := exists_short w v main
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := L.min' h
  exact ⟨i,(Finset.mem_filter.mp (L.min'_mem h)).2,fun r hr ht =>
    (show r < i from hr).not_ge (L.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩))⟩

theorem kernel (i : Fin v.order) (hi : i.val ≠ 0) :
    (orbit w v i).action.toPerm.ker = Subgroup.centralizer (B.factor U : Set B.cover.denote) := by
  obtain ⟨y,rfl⟩ := v.number.surjective i
  exact (changed w v y (fun he => hi (he.symm ▸ zero w v))).2

def small (h : v.order ≤ (Scales.mk D).P ^ sparseExponent a 0) : w.Action a :=
  let i := pick w v main
  let p := orbit w v i.val
  ⟨p.points.length,p.action.toPerm,kernel w v i.val i.property.1.1,fun he =>
    ((Roster.orbit_size _ _ _ _).trans_eq (Fintype.card_fin _)).trans
      (Nat.mul_le_mul (w.count_le v.split he) h)⟩

theorem size (h : v.order ≤ (Scales.mk D).P ^ sparseExponent a 0) (he : J.cyclicLifts = []) :
    (small w v main h).n ≤ J.logIndex * D ^ ShortClass.degreePower :=
  (pick w v main).property.1.2.trans (Nat.mul_le_mul_right _ (w.count_le v.split he))

end Tags

end GI.LogSquared.ProjectionRAM
end
