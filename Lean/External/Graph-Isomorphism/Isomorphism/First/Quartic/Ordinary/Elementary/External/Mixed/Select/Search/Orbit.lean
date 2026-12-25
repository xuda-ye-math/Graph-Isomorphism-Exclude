module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Search.Track

@[expose] public section

/-!
# Computing a moved orbit using the outer block

The orbit computation retains words in the full action. Only comparisons
read the outer block. Consequently the same representative list can be
used both in the quotient and for subsequent stabilizer computations.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

open GI.RAM.QuarticProjection.Listed

variable {α β : Type} {Γ : Formula.Context α} {t : α → Track}

namespace Observed

variable (h : Observed Γ t)
include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j z, Δ.val (r j) z = Γ.val j (e z)) : Observed Δ (fun z => t (e z)) :=
  ⟨h.known.pull e r he,h.rank.pull e r he⟩

theorem reindex (e : β → α) : Observed (Γ.reindex e) (fun z => t (e z)) :=
  h.pull e id (fun _ _ => rfl)

theorem matches_outer :
    Seed.Matches Γ (fun i => (t i).p.outerAct) (fun i => (t i).y)
      (fun i => (t i).p.jact) := by
  intro β Δ e r he g k hg hk
  have hn := h.known.scene.count.pull (Δ := Δ) e r he
  let j := fun z => (t (e z)).p.rank (t (e z)).y
  have hj : Num Δ (fun z => (j z).val) := h.rank.pull e r he
  have h₁ := (h.known.motion.atPoint e r he g hg).inv hn
  have h₂ := (h.known.motion.atPoint e r he k hk).inv hn
  apply (Anchor.equal (h₁.apply (j := j) hj) (h₂.apply (j := j) hj)).congr
  intro z
  simp only [j,Pass.image,Fin.val_inj,Equiv.apply_eq_iff_eq]

theorem reps : PermList Γ (fun i => (t i).reps.map (t i).p.jact) :=
  Seed.stages (fun i => (t i).p.outerAct) (fun i => (t i).y)
    (fun i => (t i).p.jact) (fun i => (t i).p.rows)
    h.known.scene.degree h.known.scene.count h.known.internal_terminal
    (fun _ => Sift.orbitReps_length _ _ _) h.matches_outer

theorem orbit : Numbered Γ (fun i => (t i).A) := by
  refine ⟨h.known.scene.degree,h.reps,?_⟩
  intro β Δ e r he g k hg hk
  exact (h.matches_outer Δ e r he g k hg hk).congr
    (fun z => congrArg bit (propext ((t (e z)).same (g z) (k z))))

theorem images : PermList Γ (fun i => (t i).p.rows.map (t i).A.label) :=
  h.orbit.convert.list (fun i => (t i).p.rows) h.known.internal_terminal

end Observed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

