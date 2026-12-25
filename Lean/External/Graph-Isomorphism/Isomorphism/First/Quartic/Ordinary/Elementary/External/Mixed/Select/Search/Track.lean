module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Route

@[expose] public section

/-!
# A transitive restriction in breadth-first order

The first list of representatives is already free of duplicate
images. Its induced numbering therefore agrees exactly with the
point order consumed by the maximal partition search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

structure Track where
  p : Pass
  y : p.a.X
  g : p.J
  moved : p.outerAct.act y g ≠ y

namespace Track

variable (t : Track)

abbrev U := ↥(Selection.orbit t.p.outerAct t.p.rows t.y)
abbrev reaches := Selection.reaches t.p.outerAct t.p.rows (internal_generated _) t.y

def start : t.U :=
  ⟨t.y,by simpa only [RightAction.act_one] using t.reaches 1⟩

instance nontrivial : Nontrivial t.U :=
  ⟨⟨_,t.reaches t.g⟩,t.start,fun he => t.moved (congrArg Subtype.val he)⟩

abbrev reps := Sift.orbitReps t.p.outerAct t.y t.p.rows
abbrev ρ := Selection.together t.p.outerAct t.p.rows (internal_generated _) t.y
abbrev xs := Selection.points t.p.outerAct t.p.rows (internal_generated _) t.y

theorem full : ∀ u, u ∈ t.xs :=
  Selection.points_full t.p.outerAct t.p.rows (internal_generated _) t.y

abbrev A : Labels :=
  ⟨t.p.J,t.U,t.ρ,t.start,t.reps,t.full,t.p.a.n,t.p.jact⟩

theorem reps_length : t.reps.length = t.A.m := by
  change _ = Fintype.card ↥(Selection.orbit t.p.outerAct t.p.rows t.y)
  rw [Fintype.card_coe]
  exact (Sift.reached_card _ _ _ _).symm

theorem no_prune : t.A.reps = t.reps :=
  (Sift.prune_sublist t.ρ t.start t.reps).eq_of_length (t.A.length.trans t.reps_length.symm)

theorem order : t.xs.map t.A.number = List.finRange t.A.m := by
  have he : t.A.order.points = t.xs := by
    change t.A.reps.map t.A.point = _
    rw [t.no_prune]
    rfl
  rw [← he,← Ordered.listing,List.map_map]
  change (List.finRange t.A.m).map (fun i => t.A.number (t.A.number.symm i)) = _
  simp

theorem same (g h : t.p.J) :
    t.p.outerAct.act t.y g = t.p.outerAct.act t.y h ↔ t.A.point g = t.A.point h :=
  ⟨fun he => Subtype.ext he,fun he => congrArg Subtype.val he⟩

theorem moved_rank (u : t.U) (g : t.p.J) :
    t.A.number (t.ρ.act u g) = (RightAction.ofPerm t.A.label).act (t.A.number u) g := by
  rw [RightAction.ofPerm_act,← map_inv]
  change _ = t.A.number (t.ρ.toPerm g⁻¹ (t.A.number.symm (t.A.number u)))
  rw [t.A.number.symm_apply_apply,map_inv,RightAction.inv_toPerm_apply]

end Track

variable {α : Type} {Γ : Formula.Context α} {t : α → Track}

structure Observed (Γ : Formula.Context α) (t : α → Track) : Prop where
  known : Known Γ (fun i => (t i).p)
  rank : Num Γ (fun i => ((t i).p.rank (t i).y).val)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

