module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Outcome
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.LocalPlay

@[expose] public section

/-!
# The first search followed by its selected continuation

Test the search result before asking any question. The table adapter
needs valid replies only on the actual table branch.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

private theorem seed_case {X Y : Type} (t : X ⊕ Y) (h : t.isRight = true) :
    ∃ y, t = .inr y := by
  cases t with
  | inl => contradiction
  | inr y => exact ⟨y,rfl⟩

private theorem answer_case {X Y : Type} (t : X ⊕ Y) (h : ¬ t.isRight = true) :
    ∃ x, t = .inl x := by
  cases t with
  | inl x => exact ⟨x,rfl⟩
  | inr => exact (h rfl).elim

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha hb

variable (f : ∀ i, (u i).Answers)

theorem play_hit (y : ∀ i, ((u i).equation (a i) (b i)).Reply)
    (hy : ∀ i, ((u i).first (a i) (b i)).out = .inl (y i)) :
    Plays Γ (fun i => (u i).trace (f i) ((u i).one (a i) (b i)))
      (fun i => Solvable.reply ((u i).localAction (a i)) (((u i).one (a i) (b i)).run (f i))) := by
  apply (Plays.done (h.hit hw a b ha hb y hy)).congr
  · intro i
    unfold Source.trace
    rw [((u i).one_hit (a i) (b i) (f i) (y i) (hy i)).1,List.map_nil]
  exact fun i => congrArg (Solvable.reply ((u i).localAction (a i)))
    ((u i).one_hit (a i) (b i) (f i) (y i) (hy i)).2.symm

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

variable (hf : ∀ i, (u i).clean (f i) ((u i).one (a i) (b i)))

include hf

theorem play_seed (z : ∀ i, ((u i).equation (a i) (b i)).Seed)
    (hz : ∀ i, ((u i).first (a i) (b i)).out = .inr (z i)) :
    Plays Γ (fun i => (u i).trace (f i) ((u i).one (a i) (b i)))
      (fun i => Solvable.reply ((u i).localAction (a i)) (((u i).one (a i) (b i)).run (f i))) := by
  have g := fun i => (u i).one_table (a i) (b i) (f i) (z i) (hz i)
  have hclean : ∀ i, (u i).clean (f i) ((u i).table (a i) (b i) (z i)) := by
    intro i x hx
    apply hf i x
    rw [(g i).1]
    exact hx
  apply (h.table_play hw a b ha hb f z hz good rate actual hd hclean).congr
  · exact fun i => congrArg (List.map ((u i).message (f i))) (g i).1.symm
  exact fun i => congrArg (Solvable.reply ((u i).localAction (a i))) (g i).2.symm

theorem play_one :
    Plays Γ (fun i => (u i).trace (f i) ((u i).one (a i) (b i)))
      (fun i => Solvable.reply ((u i).localAction (a i)) (((u i).one (a i) (b i)).run (f i))) := by
  let t := fun i => ((u i).first (a i) (b i)).out
  apply Plays.cases (h.hasSeed hw a b ha hb)
  · let e := @Subtype.val α (fun i => (t i).isRight = true)
    choose z hz using fun i => seed_case (t (e i)) i.property
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_seed
      (hw.reindex e) (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e)
      (fun i => f (e i)) good (fun i => rate (e i)) (fun i => actual (e i)) (hd.reindex e)
      (fun i => hf (e i)) z hz
  let e := @Subtype.val α (fun i => ¬ (t i).isRight = true)
  choose y hy using fun i => answer_case (t (e i)) i.property
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_hit
    (hw.reindex e) (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e)
    (fun i => f (e i)) y hy

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

