module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Action
public import GIMachine.First.Quartic.Projection.Cyclic.Spread
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Stabilizing a transmitted block

Orbit comparisons can be performed in the joint action but the Schreier
representatives must stay in the original cover. Using the cover for both
the Schreier list and the subsequent compression preserves the generator
order required by the projected cells and by the enlarged chart.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join.Data

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {X : α → Query}
    (h : Data Γ X) (i : ∀ a, (X a).a.labels)
    (hi : Num Γ (fun a => label (X a).a (i a)))

include h hi

theorem sameBlock :
    Seed.Matches Γ (fun a => (X a).orbit) i (fun a => (X a).carrier) := by
  intro β Δ e r hr g u hg hu
  have z := h.pull (Δ := Δ) e r hr
  have k := hi.pull (Δ := Δ) e r hr
  have p := z.move g hg (fun a => i (e a)) k
  have q := z.move u hu (fun a => i (e a)) k
  apply (First.Quartic.LabelScheme.bit_eq_num p q).congr
  intro a
  exact congrArg bit (propext (label_injective (X (e a)).a).eq_iff)

theorem rows (l : ∀ a, List (X a).child.frame.G)
    (hl : PermList Γ (fun a => (l a).map (X a).carrier)) :
    PermList Γ (fun a =>
      ((X a).child.problem.blockRows (X a).a.system (i a) (l a)).map (X a).carrier) := by
  have hs := (QuarticProjection.Cyclic.transversal (Γ := Γ)
    (n := fun a => (X a).n) (S := fun a => (X a).child.frame.G)
    (Y := fun a => (X a).a.labels) (ρ := fun a => (X a).orbit)
    (x := i) (u := fun a => (X a).carrier) l h.parent.degree h.count (h.sameBlock i hi) hl).2
  apply Word.congr (hs.compressed h.parent.degree)
  intro a
  let N := (X a).child.frame
  exact congrArg (Codec.permutation (X a).n).list.put
    (Window.compress_map (X a).carrier N.numberedDomain.faithful N.domain.member_iff
      groupMember_spec (Sift.stabilizerList (X a).orbit (i a) (l a)))

theorem addedRoots : PermList Γ (fun a =>
    ((X a).child.problem.blockRows (X a).a.system (i a) (X a).child.problem.roots).map
      (X a).joint) :=
  h.transfer _ (h.rows i hi (fun a => (X a).child.problem.roots) h.parent.roots)

theorem fixedGens : PermList Γ (fun a =>
    ((X a).child.problem.blockRows (X a).a.system (i a) (X a).child.frame.gens).map
      (X a).carrier) :=
  h.rows i hi (fun a => (X a).child.frame.gens) h.parent.columns.gens

end GI.Quartic.Large.Linear.Jobs.Join.Data
