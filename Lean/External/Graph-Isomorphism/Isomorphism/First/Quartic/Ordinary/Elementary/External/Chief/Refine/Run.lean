module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Descent

@[expose] public section

/-!
# Uniform implementation of the upper chief refinement

On a perfect step the output is the input upper list. Otherwise
the program extracts a prime interval and computes a chief factor
by bounded normal descent. The seed is retained by the caller.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

open GI.ChiefStep

section

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} {B : M.NormalNode} (e : Elementary M B)

variable (U : B.Head)

theorem keep (hp : U.upper.group ≤ (B.derivedOver M.domain U.upper M.gens M.generated).group) :
    (refineHead M B U).upper = U.upper := by
  unfold refineHead
  dsimp only
  rw [dite_eq_left hp]

theorem reduce (hp : ¬ U.upper.group ≤ (B.derivedOver M.domain U.upper M.gens M.generated).group)
    (ha : IsMulCommutative (sectionGroup B.group U.upper.group)) :
    let v := (elementary M B U.upper U.strict ha).val
    (refineHead M B U).upper = (shrink (Fintype.card P ^ 2) v
      (v.upper.group.card_le_card_group.trans (card_bound M))).upper := by
  unfold refineHead
  dsimp only
  rw [dite_eq_right hp]

end

theorem refine : Refines := by
  intro α Γ p d m _ P _ _ M u v degree ambient B z lower upper _
  have h : Base (M := M) Γ u B := ⟨fun i => ⟨v i⟩,degree,ambient,lower⟩
  let U := fun i => (z i).upper
  let perfect := fun i => (U i).group ≤ ((B i).derivedOver (M i).domain (U i)
    (M i).gens (M i).generated).group
  apply cases_word (h.perfect U upper)
  · apply Word.congr (upper.reindex Subtype.val)
    intro i
    dsimp only
    rw [keep _ i.property]
  let f := @Subtype.val α fun i => ¬ perfect i
  have ha : ∀ i, IsMulCommutative (sectionGroup (B (f i)).group (U (f i)).group) := by
    intro i
    exact (z (f i)).kind.resolve_right (fun w => i.property
      (((B (f i)).section_perfect (M (f i)).domain (U (f i))
        (M (f i)).gens (M (f i)).generated).mpr w.1))
  have hx := (h.reindex f).extract (fun i => U (f i)) (fun i => (z (f i)).strict)
    ha (upper.reindex f)
  apply Word.congr hx.finish
  intro i
  dsimp only
  rw [reduce _ i.property (ha i)]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

