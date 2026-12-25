module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Witness
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Root
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Assembly.Run

@[expose] public section

/-!
# Dispatch of the perfect subgroup to a nontrivial image

If the first search is empty, faithfulness forces the local search
to succeed. The selected coordinate is a homomorphism in this case.
If a moved position exists, the remaining input for the transitive
restriction is its rank.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Flagged

variable {α : Type} {Γ : Formula.Context α} {G : α → Type} [∀ i, Group (G i)]
    {n cap : α → ℕ} {u : ∀ i, G i →* Perm (n i)}
    {D E : ∀ i, Selection.Supplied (G i) (cap i)}

theorem congr (h : Flagged Γ u D) (eq : ∀ i, D i = E i) : Flagged Γ u E :=
  funext eq ▸ h

theorem cases {P : α → Prop} (hp : Num Γ (fun i => bit (P i)))
    (yes : Flagged (Γ.reindex (@Subtype.val α P)) (fun z => u z.val) (fun z => D z.val))
    (no : Flagged (Γ.reindex (@Subtype.val α (fun i => ¬ P i)))
      (fun z => u z.val) (fun z => D z.val)) : Flagged Γ u D :=
  ⟨cases_word hp yes.lower no.lower,cases_word hp yes.upper no.upper⟩

end Flagged

namespace Pass

variable (x : Pass) (hn : ¬x.soluble) (z : x.J × x.a.X)

include hn in
theorem home_exists (st : x.move = none) : ∃ z, x.atHome = some z := by
  let _ := x.nontrivial hn
  exact Option.ne_none_iff_exists'.mp (Selection.detected _ _ _ (internal_generated _) _
    x.a.d.full x.a.faithful (x.H.subtype_injective.comp x.J.subtype_injective) st)

theorem coord_nontrivial (st : x.move = none) (hz : x.atHome = some z) :
    Nontrivial (x.coord st z.2).range :=
  (Subgroup.nontrivial_iff_exists_ne_one _).mpr
    ⟨_,⟨z.1,rfl⟩,of_decide_eq_true (List.find?_some (p := x.active) hz)⟩

theorem home_eq (st : x.move = none) (hz : x.atHome = some z) :
    x.search hn = Selection.bounded x.rows (internal_generated _) (x.coord st z.2)
      (x.coord_nontrivial z st hz) (x.coord_bound st z.2) := by
  unfold search Selection.flagSearch
  split
  · rename_i he
    cases st.symm.trans he
  split
  · rename_i he
    cases hz.symm.trans he
  rename_i y he
  cases Option.some.inj (he.symm.trans hz)
  rfl

theorem has_motion (hz : x.move = some z) : x.outerAct.act z.2 z.1 ≠ z.2 :=
  of_decide_eq_true (List.find?_some (p := x.moves) hz)

theorem radius : 2^(97 * Nat.card x.a.X) ≤ x.a.cap := by
  rw [Nat.card_eq_fintype_card]
  exact le_max_left _ _

abbrev moving (hz : x.move = some z) : x.Supply :=
  Selection.moving x.outerAct x.rows (internal_generated _) z.2 x.η x.a.R.points
    x.faithful_j x.a.R.complete x.radius z.1 (x.has_motion z hz)

theorem move_eq (hz : x.move = some z) : x.search hn = x.moving z hz := by
  unfold search Selection.flagSearch
  split
  · rename_i y he
    cases Option.some.inj (he.symm.trans hz)
    rfl
  rename_i he
  cases hz.symm.trans he

end Pass

def Moves : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (x : α → Pass)
    (z : ∀ i, (x i).J × (x i).a.X) (hz : ∀ i, (x i).move = some (z i)),
    Known Γ x → Num Γ (fun i => ((x i).rank (z i).2).val) →
    Flagged Γ (fun i => (x i).jact) (fun i => (x i).moving (z i) (hz i))

variable {α β : Type} {Γ : Formula.Context α} {x : α → Pass}

namespace Known

variable (h : Known Γ x)
include h

theorem fixed_branch (hn : ∀ i, ¬ (x i).soluble) (st : ∀ i, (x i).move = none) :
    Flagged Γ (fun i => (x i).jact) (fun i => (x i).search (hn i)) := by
  choose z hz using fun i => (x i).home_exists (hn i) (st i)
  have cmp : Bounded.Compares Γ (fun i => (x i).jact) (fun i => (x i).coord (st i) (z i).2) := h.compares st (fun i => (z i).2) (h.local_rank z st hz)
  exact (Bounded.run (fun i => (x i).rows) (fun _ => internal_generated _)
    h.scene.degree h.scene.cap h.internal_terminal
    (fun i => (x i).coord_nontrivial (z i) (st i) (hz i))
    (fun i => (x i).coord_bound (st i) (z i).2) cmp).congr
    (fun i => ((x i).home_eq (hn i) (z i) (st i) (hz i)).symm)

theorem moving_branch (run : Moves) (hn : ∀ i, ¬ (x i).soluble)
    (hm : ∀ i, (x i).move ≠ none) :
    Flagged Γ (fun i => (x i).jact) (fun i => (x i).search (hn i)) := by
  choose z hz using fun i => Option.ne_none_iff_exists'.mp (hm i)
  exact (run x z hz h (h.moved_rank z hz)).congr
    (fun i => ((x i).move_eq (hn i) (z i) (hz i)).symm)

end Known

theorem searches_of_moves (run : Moves) : Searches := by
  intro α Γ x hn h
  have H : Flagged Γ (fun i => (x i).jact) (fun i => (x i).search (hn i)) := by
    apply Flagged.cases h.stationary
    · exact (h.reindex Subtype.val).fixed_branch (fun i => hn i.val) (fun i => i.property)
    · exact (h.reindex Subtype.val).moving_branch run (fun i => hn i.val) (fun i => i.property)
  exact ⟨h,H.lower,H.upper⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

