module

public import GIReduce.LogSquared.Positions.TreeLocalGap

@[expose] public section

/-! # Preserve the full join while removing low-movement perfect subgroups -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.LocalGap

open Subgroup
variable {G I Q : Type} [Group G] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named G I) (π : G →* Q) (f : ∀ i, G →* T i)

variable [Fintype I] (t : ℕ)

structure Cut (B : Finset I) (J L : Subgroup G) : Prop where
  below : L ≤ J
  keeps : L ⊔ part A π f t B = J ⊔ part A π f t B
  solvable : Group.IsSolvable (part A π f t B ⊓ L : Subgroup G)

theorem Cut.full {B : Finset I} {J L : Subgroup G} (c : Cut A π f t B J L) :
    L ⊔ Passive.join A π.ker t = J ⊔ Passive.join A π.ker t := by
  have he := congrArg (· ⊔ Passive.join A π.ker t) c.keeps
  simpa only [sup_assoc,sup_eq_right.mpr (show part A π f t B ≤ _ from inf_le_left)] using he

variable (step : Finset I → Subgroup G → Subgroup G)
    (ok : ∀ B : Finset I, B.card ≤ 4*t → ∀ J, Cut A π f t B J (step B J))

def sweep (J : Subgroup G) (bs : List (Finset I)) := bs.foldl (fun H B => step B H) J

include ok in
theorem sweep_spec (J : Subgroup G) (bs : List (Finset I)) (bound : ∀ B ∈ bs, B.card ≤ 4*t) :
    let L := sweep step J bs
    L ≤ J ∧ L ⊔ Passive.join A π.ker t = J ⊔ Passive.join A π.ker t ∧
      ∀ B ∈ bs, Group.IsSolvable (part A π f t B ⊓ L : Subgroup G) := by
  induction bs generalizing J with
  | nil => exact ⟨le_rfl,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons B bs ih =>
    have c := ok B (bound B List.mem_cons_self) J
    obtain ⟨h,e,r⟩ := ih (step B J) (fun _ hb => bound _ (List.mem_cons_of_mem _ hb))
    refine ⟨h.trans c.below,e.trans (c.full A π f t),?_⟩
    intro U hu
    rcases List.mem_cons.mp hu with rfl | hu
    · have _ := c.solvable
      exact Group.isSolvable_of_isSolvable_injective
        (inclusion_injective (inf_le_inf_left _ h))
    exact r U hu

include ok in
theorem finish [DecidableEq I] (h : Labels A π f) (l : List I) (full : ∀ i, i ∈ l) :
    let L := sweep step ⊤ (GI.Tables.Subset.choices l (4*t))
    L ⊔ Passive.join A π.ker t = ⊤ ∧ Gap (A.onGroup L.subtype) (π.ker.subgroupOf L) t := by
  obtain ⟨_,e,r⟩ := sweep_spec A π f t step ok ⊤ (GI.Tables.Subset.choices l (4*t))
    (fun _ hb => (GI.Tables.Subset.choices_iff.mp hb).2)
  exact ⟨e.trans (top_sup_eq _),sufficient A π f t h _ (fun B hb =>
    r B (GI.Tables.Subset.choices_iff.mpr ⟨fun i _ => full i,hb⟩))⟩

end GI.LogSquared.Positions.Mixed.Passive.LocalGap
end
