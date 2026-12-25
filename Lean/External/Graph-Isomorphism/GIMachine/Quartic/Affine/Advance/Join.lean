module

public import GIMachine.Quartic.Affine.Advance.Color
public import GIMachine.Quartic.Affine.Advance.Sum
public import GIMachine.Quartic.Affine.Advance.Projection

@[expose] public section

/-!
# Appending the selected alternating subgroups

The new subgroup uses the exact compression of the two source lists.
Before compression each source generator acts trivially on the other
letter domain. Afterwards each required row is recovered by matching
the faithful source permutation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

open Nonprincipal SumRows

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {K : ∀ a, (M a).NormalNode} {a R : α → ℕ}
    {L : ∀ i, (M i).NormalNode} {A : ∀ i, (M i).Packet (K i)}
    {B : ∀ i, (M i).Packet (L i)}

omit [∀ a, DecidableEq (P a)] in
theorem Covered.projection (h : Covered Γ u (fun i => (A i).cover)) :
    PermList Γ (fun i => (A i).chosen.gens.map (reading (A i).data)) :=
  Word.congr h.letters fun i => congrArg (Codec.permutation _).list.put (cover_letters (A i))

omit [∀ a, DecidableEq (P a)] in
theorem sumImages (hs : Covered Γ u (fun i => (A i).cover))
    (ht : Covered Γ u (fun i => (B i).cover))
    (ha : ∀ i, (A i).chosen.group ≤ (B i).data.invisible)
    (hb : ∀ i, (B i).chosen.group ≤ (A i).data.invisible) :
    PermList Γ (fun i => ((A i).chosen.gens ++ (B i).chosen.gens).map
      (reading ((A i).data.sum (B i).data))) := by
  let l := fun i => (A i).chosen.gens
  let r := fun i => (B i).chosen.gens
  let f := fun i => reading (A i).data
  let g := fun i => reading (B i).data
  have hl := Atom.Probe.count (l := l) (f := fun i => u i) hs.gens
  have hr := Atom.Probe.count (l := r) (f := fun i => u i) ht.gens
  have n : Num Γ (fun i => (A i).data.letters.count) := hs.count
  have m' : Num Γ (fun i => (B i).data.letters.count) := ht.count
  have h₁ := join l f (fun _ _ => 1) n m' hs.projection (SumRows.ones l m' hl)
  have h₂ := join r (fun _ _ => 1) g n m' (SumRows.ones r n hr) ht.projection
  apply Word.congr (h₁.append h₂)
  intro i
  dsimp only
  rw [List.map_append]
  apply congrArg (Codec.permutation _).list.put
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro y hy
    have h := (A i).chosen.generated.le (show y ∈ listGroup (l i) from Subgroup.subset_closure hy)
    erw [sum_reading _ _ ((A i).inside h) ((B i).data.support_le (ha i h)),
      reading_hidden _ (ha i h)]
  · apply List.map_congr_left
    intro y hy
    have h := (B i).chosen.generated.le (show y ∈ listGroup (r i) from Subgroup.subset_closure hy)
    erw [sum_reading _ _ ((A i).data.support_le (hb i h)) ((B i).inside h),
      reading_hidden _ (hb i h)]

theorem joinCover (hm : Num Γ m) (v : ∀ i, Descent.View (M i) (u i))
    (hs : Covered Γ u (fun i => (A i).cover))
    (ht : Covered Γ u (fun i => (B i).cover))
    (hl : ∀ i, (L i).group ≤ (K i).group)
    (ha : ∀ i, (A i).chosen.group ≤ ((M i).action.layerAction (L i).group).ker)
    (hb : ∀ i, (L i).group ≤ (A i).data.invisible) :
    Covered Γ u (fun i => ((A i).append (B i) (hl i) (ha i) (hb i)).cover) := by
  let D := fun i => (A i).append (B i) (hl i) (ha i) (hb i)
  let l := fun i => (A i).chosen.gens ++ (B i).chosen.gens
  let t := fun i => searchView (v i)
  have hs' : PermList Γ (fun i => (l i).map (t i).act) := by
    apply Word.congr (hs.gens.append ht.gens)
    intro i
    simp only [l,t,List.map_append,search_act]
    rfl
  refine ⟨hs.count.add ht.count,hs.colors.add ht.colors,?_,?_,?_⟩
  · exact BundleCode.append (fun i => (A i).data.letters) (fun i => (B i).data.letters)
      hs.count ht.count hs.colors hs.color ht.color
  · apply Word.congr (Atom.Pointwise.reduced t l hm hs')
    intro i
    simp only [t,search_act]
    rfl
  · have h := sumImages hs ht (fun i => (ha i).trans (B i).trivial)
      (fun i => (B i).below.trans (hb i))
    apply Word.congr (compressedRows t l (fun i => reading (D i).data) hm
      (hs.count.add ht.count) hs' h)
    intro i
    exact congrArg (Codec.permutation _).list.put (cover_letters (D i)).symm

end GI.RAM.First.Quartic.Inflation.Affine.Principal
