module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cover.Search
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Images

@[expose] public section

/-!
# The accepted orbit and the enlarged cover in row order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open Formula Image GI.Position.Equalizer GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.Tables

open GI.Position.Batches Local
open GI.RAM.First.Affine.Chart

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

theorem selected_points (a : Task) (B : Finset (board a).X) (hit : a.N.search = some B) :
    a.N.selectedRows.points = (a.N.trial B).map (a.N.seedAction.act B) := by
  unfold GI.Position.Batches.Mixed.Node.selectedRows
  split
  · rename_i h
    rw [hit] at h
    contradiction
  · rename_i h
    rw [hit] at h
    cases h
    rfl

namespace Input

variable (h : Input Γ a)
include h

theorem selected (old : ∀ i, (a i).S.policy = none) : Roster Γ (board ∘ a) (fun i => (a i).N.selectedRows.points) := by
  choose B hit using h.found old
  let s := fun i => (a i).N.trial (B i)
  let n := fun i => (s i).length
  have t := h.trial B hit
  apply Archive.Visible.congr (l := fun i => (s i).map ((a i).N.seedAction.act (B i)))
    _ (fun i => (selected_points _ _ (hit i)).symm)
  apply Archive.map s (fun i => (a i).N.seedAction.act (B i))
    (t.count.congr fun _ => List.length_map _)
  apply moved (Γ := Γ.bindFin n) (a := a ∘ Sigma.fst) (I := fun z => B z.1)
    ((h.located B hit).liftFin n) (fun z => (s z.1).get z.2)
  let j : ∀ z : Σ i, Fin (n i), Fin ((s z.1).map (a z.1).act).length :=
    fun z => ⟨z.2.val, by rw [List.length_map]; exact z.2.isLt⟩
  apply Word.congr ((t.liftFin n).get (h.width.liftFin n) (i := j) (Num.finIndex Γ n))
  intro z
  simp only [List.get_eq_getElem,List.getElem_map,j,s,Function.comp_apply]

theorem translated (B : ∀ i, Finset (board (a i)).X) (v : Shown Γ (board ∘ a) B) :
    Roster Γ (board ∘ a) (fun i => ((a i).N.translations (B i)).points) := by
  let s := fun i => Sift.orbitReps (a i).N.seedAction (B i) (a i).N.R.actual
  let n := fun i => (s i).length
  have hc : Num Γ (fun i => Fintype.card (Finset (a i).N.X)) :=
    h.power.congr fun _ => Fintype.card_finset.symm
  have t : PermList Γ (fun i => (s i).map (a i).act) :=
    Seed.stages (fun i => (a i).N.seedAction) B (fun i => (a i).act)
      (fun i => (a i).N.R.actual) h.width hc h.actual
      (fun i => Sift.orbitReps_length _ _ _) (sameImages (a := a) v)
  apply Archive.map s (fun i => (a i).N.seedAction.act (B i))
    (t.count.congr fun _ => List.length_map _)
  apply moved (Γ := Γ.bindFin n) (a := a ∘ Sigma.fst) (I := fun z => B z.1)
    (v.liftFin n) (fun z => (s z.1).get z.2)
  let j : ∀ z : Σ i, Fin (n i), Fin ((s z.1).map (a z.1).act).length :=
    fun z => ⟨z.2.val, by rw [List.length_map]; exact z.2.isLt⟩
  apply Word.congr ((t.liftFin n).get (h.width.liftFin n) (i := j) (Num.finIndex Γ n))
  intro z
  simp only [List.get_eq_getElem,List.getElem_map,j,s,Function.comp_apply]

theorem enlarged (r : ∀ i, (a i).N.Rows)
    (v : Roster Γ (board ∘ a) (fun i => (r i).points)) :
    Roster Γ (board ∘ a) (fun i => (a i).N.enlarged (r i)) := by
  let s := fun i => (r i).points
  let l := fun i => (a i).N.supports
  let n := fun i => (s i).length
  let m := fun z : Σ i, Fin (n i) => (l z.1).length
  apply dedup (A := board ∘ a) (l := fun i => ((s i) ×ˢ (l i)).map (fun u => u.1 ∪ u.2))
  apply Archive.product s l (fun _ u => u.1 ∪ u.2)
    (Archive.Visible.count v) (Archive.Visible.count h.supports)
  exact Shown.union (Γ := (Γ.bindFin n).bindFin m)
    (A := fun z => board (a z.1.1)) (I := fun z => (s z.1.1).get z.1.2)
    (J := fun z => (l z.1.1).get z.2)
    ((Archive.Visible.entries v).liftFin m)
    (Archive.Visible.entries (Archive.Visible.liftFin h.supports n))

theorem cover : Roster Γ (board ∘ a) (fun i => (a i).C.p.points) := by
  rcases h.guided with old|⟨fresh,v⟩
  · apply Archive.Visible.congr (h.enlarged (fun i => (a i).N.selectedRows) (h.selected old))
    intro i
    change _ = (Policy.rule (a i).S.policy (a i).N).p.points
    rw [old i]
    rfl
  let B := fun i => Policy.seed (a i).S.policy (a i).N
  apply Archive.Visible.congr
    (h.enlarged (fun i => (a i).N.translations (B i)) (h.translated B v))
  intro i
  change _ = (Policy.rule (a i).S.policy (a i).N).p.points
  rw [Policy.guided _ _ (fresh i)]
  rfl

theorem atRow (j : ∀ i, Fin (a i).C.p.points.length) (hj : Num Γ (fun i => (j i).val)) :
    Shown Γ (board ∘ a) (fun i => (a i).C.p.atRow (j i)) :=
  Archive.Visible.get h.cover j hj

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

