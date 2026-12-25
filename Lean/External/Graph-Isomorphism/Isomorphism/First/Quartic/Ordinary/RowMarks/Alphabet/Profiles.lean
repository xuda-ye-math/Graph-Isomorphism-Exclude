module

public import Isomorphism.First.Quartic.Ordinary.RowMarks.Alphabet.Natural
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Membership in the natural alphabet

A member of a natural point profile must be a three-cycle and must
pass the track test for the chosen pair. The first condition matters
here because the input element need not be a cycle.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.LabelScheme (bit_exists)
open GI.Tables.Fixed.Recognition

theorem chart_criterion (F : Frame) (k : F.z.Index) (u : F.A) :
    F.π u ∈ F.z.points.get k ↔
      (∃ i : Fin F.cycles.length, F.π (F.cycles.get i) = F.π u) ∧ F.tracks (F.entry k) u := by
  rw [← F.entry_eq,Frame.point,Sample.point,Finset.mem_filter,List.mem_toFinset,
    ← F.cycles_map,List.mem_map]
  apply and_congr_left'
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hv
    exact ⟨i,he⟩
  · rintro ⟨i,he⟩
    exact ⟨_,List.get_mem _ i,he⟩

variable {α : Type} {Γ : Formula.Context α}

theorem chart_member {F : α → Frame} (r : Ready Γ F)
    (k : ∀ i, (F i).z.Index) (hk : Num Γ (fun i => (k i).val))
    (u : ∀ i, (F i).A) (hu : Visible Γ F u) :
    Num Γ (fun i => bit ((F i).π (u i) ∈ (F i).z.points.get (k i))) := by
  let n := fun i => (F i).cycles.length
  have he := bit_exists (q := fun i t => (F i).π ((F i).cycles.get t) = (F i).π (u i)) r.length
    ((r.liftFin n).same r.cycle (Scan.Table.liftFin hu n))
  have ht := r.tracks (r.entry (i := k) hk) hu
  exact (bit_and he ht).congr (fun i =>
    congrArg bit (propext (chart_criterion (F i) (k i) (u i)).symm))

variable (x : Catalogue) (h : x.degree ≠ 0)

def chart_index (h : x.degree ≠ 0) (k : x.alpha.Index) : (x.chart h).z.Index :=
  k.cast (congrArg List.length (x.points_natural h))

theorem chart_value (h : x.degree ≠ 0) (k : x.alpha.Index) :
    x.alpha.points.get k = (x.chart h).z.points.get (x.chart_index h k) :=
  List.getElem_of_eq (x.points_natural h) k.isLt

theorem Data.natural_member {x : α → Catalogue} (r : Data Γ x) (h : ∀ i, (x i).degree ≠ 0)
    (k : ∀ i, (x i).alpha.Index) (hk : Num Γ (fun i => (k i).val))
    (g : ∀ i, (x i).v.G) (hg : Scan.Table Γ (fun i => (x i).v.act (g i))) :
    Num Γ (fun i => bit (g i ∈ (x i).alpha.points.get (k i))) := by
  apply (chart_member (r.chart_ready h) (fun i => (x i).chart_index (h i) (k i)) hk
    g (r.pad hg)).congr
  intro i
  rw [(x i).chart_value (h i)]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.RowMarks.Catalogue
