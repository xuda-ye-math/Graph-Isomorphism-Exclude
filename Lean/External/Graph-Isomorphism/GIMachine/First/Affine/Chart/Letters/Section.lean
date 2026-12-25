module

public import GIMachine.First.Affine.Chart.Letters.Marker
public import GIMachine.First.Affine.Chart.Seed.Enumerate
public import GIMachine.First.Direct.Frame

@[expose] public section

/-!
# Visible letter data of a chief section

On restriction to the seed subgroup, the presentation still acts by
the original permutations. Its upper generators project to the seed
list in order. Its kernel generators project to the lower endpoint
list, with all repetitions preserved.
-/

noncomputable section

namespace GI.RAM.First.Affine.Chart.Letters

open Formula Image GI.Tables GI.Tables.Fixed

section Geometry

variable {s d a : ℕ} {H : Type} [Group H] (x : Joint.Section d s H)
    (w : x.Seed) (hd : 5 ≤ d) (bound : Simple.ExceptionalOrder.{0} d a)
    (hs : (Scales.mk d).P ^ Simple.sparseExponent a 0 < w.order)

abbrev sectionFrame : Frame := Direct.frame w hd bound hs.not_ge

theorem section_act :
    (sectionFrame x w hd bound hs).act = x.upperBase.action.comp w.K.subtype := by
  apply MonoidHom.ext
  intro g
  change (RightAction.ofPerm x.upperBase.action).toPerm g.val = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem section_gens :
    (sectionFrame x w hd bound hs).p.gens.map (sectionFrame x w hd bound hs).act =
      w.gens.map x.upperBase.action := by
  rw [section_act]
  exact Seed.groupMap x w

theorem section_low :
    (sectionFrame x w hd bound hs).p.low.map (sectionFrame x w hd bound hs).act =
      x.factor.lower.map x.base.action := by
  rw [section_act, ← Seed.lowerMap]
  change w.groupLow.map (x.upperBase.action.comp w.K.subtype) = _
  rw [Joint.Section.Seed.groupLow, List.map_map]
  change (inside x.project.ker x.relations x.kernel_generated).map
    (x.upperBase.action ∘ x.project.ker.subtype) = _
  rw [← List.map_map, inside_map]

end Geometry

theorem sectionReady (hc : Locate.CandidatesComputer)
    {α : Type} {Γ : Context α} {s d : α → ℕ} {H : α → Type} [∀ i, Group (H i)] {a : ℕ}
    (x : ∀ i, Joint.Section (d i) (s i) (H i)) (w : ∀ i, (x i).Seed)
    (hd : ∀ i, 5 ≤ d i) (bound : ∀ i, Simple.ExceptionalOrder.{0} (d i) a)
    (hs : ∀ i, (Scales.mk (d i)).P ^ Simple.sparseExponent a 0 < (w i).order)
    (hn : Num Γ s) (hk : Num Γ d)
    (hl : PermList Γ (fun i => (x i).factor.lower.map (x i).base.action))
    (hg : PermList Γ (fun i => (w i).gens.map (x i).upperBase.action)) :
    Ready Γ (fun i => sectionFrame (x i) (w i) (hd i) (bound i) (hs i)) := by
  apply ready hc _ (fun _ => rfl) (fun _ => rfl) hn hk
  · apply Word.congr hg
    intro i
    exact congrArg (Codec.permutation (s i)).list.put
      (section_gens (x i) (w i) (hd i) (bound i) (hs i)).symm
  · apply Word.congr hl
    intro i
    exact congrArg (Codec.permutation (s i)).list.put
      (section_low (x i) (w i) (hd i) (bound i) (hs i)).symm

end GI.RAM.First.Affine.Chart.Letters
