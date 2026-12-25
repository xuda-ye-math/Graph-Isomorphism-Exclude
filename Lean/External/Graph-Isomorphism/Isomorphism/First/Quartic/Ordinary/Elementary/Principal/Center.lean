module

public import GIReduce.Abelian.Types.Labels
public import GIMachine.Quartic.Affine.Inspect.Center

@[expose] public section

/-!
# Listing the isotypic projectors on a visible normal subgroup

The first centralizer is the commutant of the restricted action. Applying
the centralizer calculation to that algebra inside itself gives its center.
The splitting algorithm then returns the projectors in the exact order used
by the comparison controller.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.FiniteAlgebra.Solvable GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (l : ∀ a, List (M a).G)
    (hl : Image.PermList Γ (fun a => (l a).map (u a)))

include h v hl

theorem typeRows :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      (splitRows (M a) (l a))) := by
  have hw := (h.restrict l hl v).commutingRows
  exact h.endCentral (fun a => commRows (M a) (l a)) (fun a => commRows (M a) (l a)) hw hw

theorem typeVisible :
    GI.RAM.Quartic.Inspect.Visible Γ (fun a => data (M a) (l a)) := by
  refine ⟨h.prime,?_,?_,?_⟩
  · exact h.endOne.congr fun a =>
      (Inspect.row_eq (M a).coords.endomorphisms _ _ (splitRows_span (M a) (l a)) 1).symm
  · apply (h.typeRows v l hl).congr
    intro a
    rw [data,Inspect.rows_eq,Inspect.gens_eq]
  intro β Δ e inc T S ht hs
  have b := h.pull (Δ := Δ) e inc.port inc.value
  have t := ht.congr fun z => Inspect.row_eq (M (e z)).coords.endomorphisms _ _
    (splitRows_span (M (e z)) (l (e z))) (T z)
  have s := hs.congr fun z => Inspect.row_eq (M (e z)).coords.endomorphisms _ _
    (splitRows_span (M (e z)) (l (e z))) (S z)
  exact (b.endMul (fun z => (T z).val) (fun z => (S z).val) t s).congr fun z =>
    (Inspect.row_eq (M (e z)).coords.endomorphisms _ _
      (splitRows_span (M (e z)) (l (e z))) (T z * S z)).symm

variable [∀ a, (listGroup (l a)).Normal]
    (hs : ∀ a, (M a).action.Simple) (hn : ∀ a, 0 < (M a).dimension)

theorem typeRoster :
    Word Γ (fun a => Elimination.rows (M a).coords.endomorphisms.tests
      ((roster (M a) (l a) (hs a) (hn a)).map fun b => b.val.val)) := by
  let : ∀ a, DecidableEq (center (M a).action (listGroup (l a))) :=
    fun a => (data (M a) (l a)).decEq
  have : ∀ a, Finite (center (M a).action (listGroup (l a))) :=
    fun a => finite_center (M a) (l a)
  have : ∀ a, IsReduced (center (M a).action (listGroup (l a))) :=
    fun a => GI.Vector.Affine.Frame.normalized_reduced (center_normalized (M a).action (listGroup (l a))) (hs a) (hn a)
  apply (h.typeVisible v l hl).labels.congr
  intro a
  rw [data,Inspect.rows_eq,roster,List.map_map,List.map_map]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Data
