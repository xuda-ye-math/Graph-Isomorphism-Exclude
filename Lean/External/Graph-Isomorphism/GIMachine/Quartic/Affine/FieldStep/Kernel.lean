module

public import GIMachine.First.Quartic.LabelScheme.Schreier
public import GIMachine.Quartic.Affine.Nonprincipal.View
public import GIReduce.Vector.Affine.Principal.Regular

@[expose] public section

/-!
# Regular image traversal and the kernel list

The dimension is the first search limit. The resulting count is the
exact size of the regular action, which is the fuel used by the
stabilizer routine. The compressed list retains the original order
of the permutation domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {L : α → Type} [∀ a, Group (L a)] [∀ a, DecidableEq (L a)]
    (h : Data Γ u x) (q : ∀ a, (M a).G →* L a)
    (hb : ∀ a, Nat.card (q a).range ≤ (M a).dimension)
    (hm : Seed.Matches Γ (fun a => SmallImage.regular (q a)) (fun _ => 1) u)

include h hb hm

theorem image_count : Num Γ (fun a => Nat.card (q a).range) := by
  let ρ := fun a => SmallImage.regular (q a)
  let l := fun a => Sift.stages (ρ a) 1 (M a).gens (M a).dimension
  have he (a : α) : (l a).length = Nat.card (q a).range := by
    have hh := SmallImage.length (q a) (M a).gens (M a).generated (M a).dimension (hb a)
    rw [SmallImage.images, List.length_map] at hh
    exact hh
  have hl := Seed.stages ρ (fun _ => 1) u (fun a => (M a).gens)
    h.degree h.dimension h.perms (fun a => (he a).le.trans (hb a)) hm
  exact (Atom.Probe.count (l := l) (f := fun a => u a) hl).congr he

variable [∀ a, DecidableEq (P a)]

theorem kernel (v : ∀ a, Descent.View (M a) (u a)) :
    PermList Γ (fun a => (SmallImage.kernel (q a) (M a).gens (M a).generated
      (M a).dimension (hb a) (M a).domain).map (u a)) := by
  let ρ := fun a => SmallImage.regular (q a)
  let _ : ∀ a, Fintype (q a).range := fun a =>
    SmallImage.enumerate (q a) (M a).gens (M a).generated (M a).dimension (hb a)
  have hc : Num Γ (fun a => Fintype.card (q a).range) :=
    (image_count h q hb hm).congr fun _ => Nat.card_eq_fintype_card
  let s := fun a => (M a).gens
  let l := fun a => Sift.orbitReps (ρ a) 1 (s a)
  have hl := Seed.stages ρ (fun _ => 1) u s h.degree hc h.perms
    (fun _ => Sift.orbitReps_length _ _ _) hm
  have ht := Schreier.list (ρ := ρ) (x := fun _ => 1) (f := u) hm h.degree l hl s h.perms
  let k := fun a => Sift.stabilizerList (ρ a) 1 (s a)
  let V := fun a => Nonprincipal.searchView (v a)
  have hv : PermList Γ (fun a => (k a).map (V a).act) := by
    apply Word.congr ht
    intro a
    exact congrArg (fun f : (M a).G →* Perm (m a) =>
      (Codec.permutation (m a)).list.put ((k a).map f)) (Nonprincipal.search_act (v a)).symm
  apply Word.congr (Atom.Probe.short V k h.degree hv)
  intro a
  exact congrArg (fun f : (M a).G →* Perm (m a) =>
    (Codec.permutation (m a)).list.put (((V a).D.reduce (k a)).map f))
      (Nonprincipal.search_act (v a))

end GI.RAM.First.Quartic.Inflation.Affine.Principal.FieldStep
