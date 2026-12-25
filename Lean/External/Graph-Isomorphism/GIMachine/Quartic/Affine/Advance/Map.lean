module

public import GIMachine.Quartic.Solvable.Evaluate.Sift
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# Arbitrary labels of a quotient map

The ordered source rows are paired with a second table of permutation
images. Faithfulness is needed only in the source representation.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.Quartic.Evaluate

section

private def permutationTags (v : Atom.View) {n : ℕ} (f : v.G →* Perm n) : Model where
  v := v
  tag g := (Codec.permutation n).put (f g)
  cap := n + 1 + n * (n + 1)
  bound _ := Codec.permutation_length_le _

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    (v : α → Atom.View) (f : ∀ i, (v i).G →* Perm (n i))

private theorem permutations (hm : Num Γ (fun i => (v i).n)) (hn : Num Γ n) :
    Operations Γ (fun i => permutationTags (v i) (f i)) where
  degree := hm
  capacity := (hn.add (Num.const _ 1)).add (hn.mul (hn.add (Num.const _ 1)))
  one := Word.congr (Scan.Table.identity hn) (fun i => congrArg
    (Codec.permutation (n i)).put (map_one (f i)).symm)
  multiply Δ e r hr g h hg hh := by
    have x : Scan.Table Δ (fun i => f (e i) (g i)) := hg
    have y : Scan.Table Δ (fun i => f (e i) (h i)) := hh
    exact Word.congr (x.mul y (hn.pull e r hr)) fun i =>
      congrArg (Codec.permutation (n (e i))).put (map_mul (f (e i)) _ _).symm
  invert Δ e r hr g hg := by
    have x : Scan.Table Δ (fun i => f (e i) (g i)) := hg
    exact Word.congr (x.inv (hn.pull e r hr)) fun i =>
      congrArg (Codec.permutation (n (e i))).put (map_inv (f (e i)) _).symm

theorem mapInside (s : ∀ i, List (v i).G) (hm : Num Γ (fun i => (v i).n)) (hn : Num Γ n)
    (hs : PermList Γ (fun i => (s i).map (v i).act))
    (hf : PermList Γ (fun i => (s i).map (f i)))
    (g : ∀ i, (v i).G) (hg : Scan.Table Γ (fun i => (v i).act (g i)))
    (inside : ∀ i, g i ∈ listGroup (s i)) :
    Scan.Table Γ (fun i => f i (g i)) := by
  have h : Tagged Γ (fun i => permutationTags (v i) (f i)) s :=
    Tagged.make hs (Atom.Probe.entries (l := s) (f := fun i => f i) hf hn)
  exact sift (permutations v f hm hn) h g hg inside

end

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem mapAt (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    {n : α → ℕ} (f : ∀ i, (M i).G →* Perm (n i)) (hn : Num Γ n)
    (hf : PermList Γ (fun i => (M i).gens.map (f i)))
    (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Scan.Table Γ (fun i => f i (g i)) := by
  refine mapInside (fun i => Nonprincipal.view (v i)) f (fun i => (M i).gens)
    h.degree hn ?_ hf g ?_ ?_
  · exact Word.congr h.perms (by intro i; simp only [Nonprincipal.view_act])
  · exact Word.congr hg (by intro i; simp only [Nonprincipal.view_act])
  · intro i
    rw [(M i).generated]
    exact Subgroup.mem_top _

end GI.RAM.First.Quartic.Inflation.Affine.Principal
