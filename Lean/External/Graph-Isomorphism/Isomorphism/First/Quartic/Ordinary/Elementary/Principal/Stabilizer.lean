module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Align
public import GITheory.Abelian.Types.Table

@[expose] public section

/-!
# The comparison representation on a projected component

The original permutations of the Schreier generators and the compressed
stabilizer list are preserved. Transferring the leaf action along the
component projection gives all matrices of the comparison child, including
the case of a single component.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Vector.Affine.Frame.Types GI.Abelian.Types
open scoped IsMulCommutative

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a))

variable [∀ i, DecidableEq (P i)]

variable (s : ∀ i, List (M i).G) [∀ i, (listGroup (s i)).Normal]
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (hc : Num Γ (fun i => (roster (M i) (s i) (hs i) (hn i)).length))
    (a : ∀ i, Labels (M i) (s i))
    (ha : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (a i).val.val))

include h v hc ha

theorem typeStabilizer :
    PermList Γ (fun i => (GI.Vector.Affine.Frame.Types.rows (M i) (s i)
      (hs i) (hn i) (a i)).map (u i)) := by
  let _ : ∀ i, DecidableEq (Labels (M i) (s i)) := fun i => labelEq (M i) (s i)
  let _ : ∀ i, Fintype (Labels (M i) (s i)) :=
    fun i => labelType (M i) (s i) (hs i) (hn i)
  have nc : Num Γ (fun i => Fintype.card (Labels (M i) (s i))) :=
    hc.congr fun i => (GI.Vector.Affine.Frame.Types.count (M i) (s i) (hs i) (hn i)).symm.trans
      Nat.card_eq_fintype_card
  exact Principal.LabelStep.stabilizer h v
    (fun i => normalized (M i).action (listGroup (s i))) a nc ha

theorem typeRecord :
    Principal.Recorded Γ u (fun i => componentRestriction (M i) (s i) (hs i) (hn i) (a i)) := by
  let r := fun i => componentRestriction (M i) (s i) (hs i) (hn i) (a i)
  have hl := h.typeStabilizer v s hs hn hc a ha
  have hp := h.endImages (fun i => (a i).val.val) ha
  refine Principal.LabelStep.transfer h v r (fun _ => rfl) ?_ ?_ ?_
  · apply h.width.congr
    intro i
    change _ = ((M i).partCoords (a i)).tests.length
    rw [GI.Vector.Affine.Frame.partCoords,List.length_map]
  · exact hp.congr (fun i => (Principal.LabelStep.part_rows (M i) (a i)).symm)
  · exact Word.congr hl fun i => congrArg (Codec.permutation (m i)).list.put
      (componentGenerators (M i) (s i) (hs i) (hn i) (a i) (u i)).symm

omit hc v [∀ i, DecidableEq (P i)] [∀ i, (listGroup (s i)).Normal] in
theorem typeColumn (y : ∀ i, (M i).V)
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i))) :
    Word Γ (fun i => Elimination.row ((M i).partCoords (a i)).tests (GI.Abelian.Types.column (a i) (y i))) := by
  apply (h.endEval (fun i => (a i).val.val) y ha hy).congr
  intro i
  simp only [Elimination.row,Elimination.values,GI.Vector.Affine.Frame.partCoords,List.map_map]
  rfl

omit [∀ i, DecidableEq (P i)] in
theorem typeWanted (b : ∀ i, Labels (M i) (s i))
    (hb : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (b i).val.val))
    (y : ∀ i, (M i).V) (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i))) :
    Word Γ (fun i => Elimination.row ((M i).partCoords (a i)).tests
      (wanted (a i) (align (M i) (s i) (hs i) (hn i) (a i) (b i)) (y i))) := by
  let g := fun i => align (M i) (s i) (hs i) (hn i) (a i) (b i)
  have hg := h.typeAlign v s hs hn hc a ha b hb
  have hi : Scan.Table Γ (fun i => u i (g i)⁻¹) :=
    Word.congr (hg.inv h.degree) (fun i => by simp only [g,map_inv])
  have hu := h.actionValue v (fun i => (g i)⁻¹) hi y hy
  exact h.typeColumn s a ha _ hu

end GI.RAM.First.Quartic.Inflation.Affine.Data
