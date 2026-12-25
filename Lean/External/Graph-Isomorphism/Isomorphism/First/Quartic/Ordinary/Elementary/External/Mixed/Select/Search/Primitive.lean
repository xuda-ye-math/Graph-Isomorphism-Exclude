module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Order

@[expose] public section

/-!
# Finishing the primitive image branch

If the image cannot be listed within the cap, the semantic flag uses
the natural alternating action. Its two actual lists are the kernel
and the stabilizer of the marked block. Both are computed on the given
faithful domain with the quotient base kept in its original order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

namespace Track

variable (t : Track)

theorem radius : 2^(97 * Nat.card t.Y) ≤ t.p.a.cap := by
  have hu : Nat.card t.U ≤ Nat.card t.p.a.X :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hy : Nat.card t.Y ≤ Nat.card t.U :=
    (GI.Blocks.search_maximal t.ρ t.xs t.p.rows t.full (internal_generated _)).card.2
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hy.trans hu))).trans t.p.radius

theorem primitive : t.τ.Primitive :=
  GI.Blocks.search_primitive t.ρ t.xs t.p.rows t.full (internal_generated _)
    (Selection.orbit_transitive _ _ _ _)

abbrev solution : t.p.Supply :=
  Selection.primitive t.τ t.ys t.cover t.p.rows (internal_generated _) t.p.η
    t.p.a.R.points t.p.faithful_j t.p.a.R.complete t.first t.radius t.primitive

abbrev fits := Selection.imageOrder t.τ t.ys t.p.rows ≤ t.p.a.cap

theorem bound (h : t.fits) : Nat.card t.τ.toPerm.range ≤ t.p.a.cap :=
  (Selection.imageOrder_eq _ _ t.cover _ (internal_generated _)).ge.trans h

theorem small (h : t.fits) :
    t.solution = Selection.bounded t.p.rows (internal_generated _) t.τ.toPerm
      (Selection.range_nontrivial _ t.primitive t.first) (t.bound h) := by
  unfold solution Selection.primitive
  rw [dite_eq_left h]

abbrev kernel := t.p.η.kernelList t.τ t.p.a.R.points t.ys t.p.rows
abbrev stabilizer := Sift.stabilizerList t.τ t.first t.p.rows

theorem large (h : ¬ t.fits) :
    t.solution.ks = t.kernel ∧ t.solution.vs = t.stabilizer := by
  unfold solution Selection.primitive
  rw [dite_eq_right h]
  exact ⟨rfl,rfl⟩

end Track

variable {α β : Type} {Γ : Formula.Context α} {t : α → Track}

namespace Observed

variable (h : Observed Γ t)
include h

theorem kernel_list :
    PermList Γ (fun i => (t i).kernel.map (t i).p.jact) :=
  kernel (fun i => (t i).p.jact) (fun i => (t i).p.η) (fun i => (t i).p.faithful_j)
    (fun i => (t i).p.a.v) (fun i => (t i).p.a.R.points) (fun i => (t i).τ)
    (fun i => (t i).B.number) (fun i => (t i).ys) (fun i => (t i).p.rows)
    (h.known.project.comp (fun i => (t i).p.J.subtype))
    (h.known.extend.comp (fun i => (t i).p.J.subtype))
    h.blocks.size h.known.scene.points h.points h.known.internal_terminal h.generators

theorem stabilizer_list :
    PermList Γ (fun i => (t i).stabilizer.map (t i).p.jact) := by
  let l := fun i => Sift.orbitReps (t i).τ (t i).first (t i).p.rows
  have hr : PermList Γ (fun i => (l i).map (t i).p.jact) :=
    Seed.stages (fun i => (t i).τ) (fun i => (t i).first) (fun i => (t i).p.jact)
      (fun i => (t i).p.rows) h.known.scene.degree h.blocks.size h.known.internal_terminal
      (fun _ => Sift.orbitReps_length _ _ _) h.blocks.same
  exact LabelScheme.Schreier.list (ρ := fun i => (t i).τ)
    (x := fun i => (t i).first) (f := fun i => (t i).p.jact) h.blocks.same
    h.known.scene.degree l hr (fun i => (t i).p.rows) h.known.internal_terminal

theorem small (fit : ∀ i, (t i).fits) :
    Flagged Γ (fun i => (t i).p.jact) (fun i => (t i).solution) := by
  exact (Bounded.run (f := fun i => (t i).τ.toPerm) (fun i => (t i).p.rows)
    (fun _ => internal_generated _) h.known.scene.degree h.known.scene.cap
    h.known.internal_terminal
    (fun i => Selection.range_nontrivial _ (t i).primitive (t i).first)
    (fun i => (t i).bound (fit i)) h.compares).congr (fun i => ((t i).small (fit i)).symm)

theorem large (fit : ∀ i, ¬ (t i).fits) :
    Flagged Γ (fun i => (t i).p.jact) (fun i => (t i).solution) :=
  ⟨Word.congr h.kernel_list (fun i => by simp only [((t i).large (fit i)).1]),
    Word.congr h.stabilizer_list (fun i => by simp only [((t i).large (fit i)).2])⟩

theorem solve : Flagged Γ (fun i => (t i).p.jact) (fun i => (t i).solution) := by
  apply Flagged.cases (P := fun i => (t i).fits) h.order
  · exact (h.reindex Subtype.val).small (fun i => i.property)
  · exact (h.reindex Subtype.val).large (fun i => i.property)

end Observed

theorem moves : Moves := by
  intro α Γ x z hz h hr
  let t : α → Track := fun i => ⟨x i,(z i).2,(z i).1,(x i).has_motion _ (hz i)⟩
  exact (show Observed Γ t from ⟨h,hr⟩).solve

theorem searches : Searches := searches_of_moves moves
theorem advances : Advances := advances_of_search searches

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

