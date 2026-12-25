module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Period

@[expose] public section

/-!
# The visible interval after the first normal search

The prime is recovered from the same lift as the one used to
generate the elementary interval. It is preserved on all later cuts.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}
    {e : ∀ i, Elementary (M i) (B i)}

structure Interval (Γ : Context α) {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    (u : ∀ i, (M i).G →* Perm (m i)) {B : ∀ i, (M i).NormalNode}
    (e : ∀ i, Elementary (M i) (B i)) : Prop extends Base (M := M) Γ u B where
  prime : Num Γ (fun i => (e i).q)
  upper : PermList Γ (fun i => (e i).upper.gens.map (u i))

namespace Interval

variable (h : Interval (M := M) (B := B) Γ u e)
include h

theorem pull {Δ : Context β} (f : β → α) (r : Γ.Key → Δ.Key)
    (hf : ∀ j z, Δ.val (r j) z = Γ.val j (f z)) :
    Interval (M := fun z => M (f z)) (B := fun z => B (f z))
      Δ (fun z => u (f z)) (fun z => e (f z)) :=
  ⟨h.toBase.pull f r hf,h.prime.pull f r hf,Word.pull h.upper f r hf⟩

theorem reindex (f : β → α) :
    Interval (M := fun z => M (f z)) (B := fun z => B (f z))
      (Γ.reindex f) (fun z => u (f z)) (fun z => e (f z)) :=
  h.pull f id (fun _ _ => rfl)

theorem liftFin (l : α → ℕ) :
    Interval (M := fun z => M z.1) (B := fun z => B z.1)
      (Γ.bindFin l) (fun z => u z.1) (fun z => e z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Interval

open GI.ChiefStep

theorem Base.extract (h : Base (M := M) Γ u B) (U : ∀ i, (M i).NormalNode)
    (lt : ∀ i, (B i).group < (U i).group)
    (ha : ∀ i, IsMulCommutative (sectionGroup (B i).group (U i).group))
    (hu : PermList Γ (fun i => (U i).gens.map (u i))) :
    Interval (M := M) (B := B) Γ u
      (fun i => (elementary (M i) (B i) (U i) (lt i) (ha i)).val) := by
  let a := fun i => (B i).belowAtom (M i).domain (U i) (lt i)
  let g := fun i => (a i).val.val
  have hg := h.pick U lt hu
  refine ⟨h,h.characteristic g hg ?_,h.grow g hg⟩
  intro i
  have : (sectionGroup (B i).group (U i).group).Normal := section_normal
  exact prime_of_atom (A := sectionGroup (B i).group (U i).group)
    (a i).property (Subgroup.mem_map_of_mem _ (a i).val.property)

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

