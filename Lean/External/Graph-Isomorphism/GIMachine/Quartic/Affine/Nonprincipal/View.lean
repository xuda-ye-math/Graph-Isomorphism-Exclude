module

public import GIMachine.Quartic.Affine.Descent.View
public import GIMachine.Quartic.Affine.Nonprincipal.Shorten
public import GIReduce.Vector.Affine.Search.Run

@[expose] public section

/-!
# Ordered views for translation and normal-subgroup searches

The translation sift uses the original point list. The chief search
uses the deduplicated list. A numbered frame already has distinct
points, so both algorithms see the same point order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

open Formula Image GI.Faithful GI.Vector.Affine GI.FiniteAlgebra.Transport

section One

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {u : M.G →* Perm m} (v : Descent.View M u)

include v in
omit [DecidableEq P] in
theorem ordered : M.points.Nodup :=
  List.Nodup.of_map v.e (by rw [v.points]; exact List.nodup_finRange _)

abbrev view : Atom.View where
  G := M.G
  X := P
  D := {
    ρ := M.π
    faithful := M.faithful
    points := M.points
    covers := M.full
    nodup := ordered v }
  n := m
  e := v.e
  order := v.points

theorem view_act : (view v).act = u := v.numbered

abbrev searchView : Atom.View where
  G := M.G
  X := P
  D := M.domain
  n := m
  e := v.e
  order := by
    change M.points.dedup.map v.e = _
    rw [List.dedup_eq_self.mpr (ordered v),v.points]

theorem search_act : (searchView v).act = u := v.numbered

end One

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)}
    (v : ∀ a, Descent.View (M a) (u a)) (x : ∀ a, Job (M a))

include v in
theorem finish (r : ∀ a, Option (GeneratorCoset (M a).G))
    (h : ∀ a, answers (r a) = (x a).solutions) (hn : Num Γ m)
    (hr : Word Γ (fun a => Solvable.reply (u a) (r a))) :
    Word Γ (fun a => Solvable.reply (u a) ((x a).finish (r a) (h a)).answer) := by
  have ht : Word Γ (fun a => Solvable.reply (view (v a)).act (r a)) :=
    hr.congr fun a => by rw [view_act]
  apply (shorten (fun a => view (v a)) r hn ht).congr
  intro a
  rw [view_act]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal
