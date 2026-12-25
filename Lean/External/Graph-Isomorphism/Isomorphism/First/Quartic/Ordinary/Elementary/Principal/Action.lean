module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Component

@[expose] public section

/-!
# Transport of a primitive projector

A permutation in the leaf cover determines the linear operator and its
inverse. Conjugation in the endomorphism algebra therefore yields the
exact new label. Equality uses the separating rows of the full algebra.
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

include h v

theorem actionRow (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
      ((M i).action.act (g i))) :=
  h.endPack (fun i => (M i).action.act (g i))
    (h.evaluate (fun i => (v i).faithful) g hg).1

theorem actionValue (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (y : ∀ i, (M i).V) (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i))) :
    Word Γ (fun i => Elimination.row (M i).coords.tests ((M i).action.act (g i) (y i))) :=
  h.endEval (fun i => (M i).action.act (g i)) y (h.actionRow v g hg) hy

theorem conjugateRow (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (T : ∀ i, Module.End (ZMod (p i)) (M i).V)
    (ht : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (T i))) :
    Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
      ((M i).action.onEnd.act (g i) (T i))) := by
  have hi : Scan.Table Γ (fun i => u i (g i)⁻¹) :=
    Word.congr (hg.inv h.degree) (fun i => by simp only [map_inv])
  let f := fun i => (M i).action.act (g i)
  let r := fun i => (M i).action.act (g i)⁻¹
  have hf := h.actionRow v g hg
  have hr := h.actionRow v (fun i => (g i)⁻¹) hi
  exact h.endMul f (fun i => T i * r i) hf (h.endMul T r ht hr)

variable (s : ∀ a, List (M a).G) [∀ a, (listGroup (s a)).Normal]
    (a b : ∀ i, Labels (M i) (s i))
    (ha : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (a i).val.val))
    (hb : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests (b i).val.val))

include ha hb

theorem hitsLabel (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i))) :
    Num Γ (fun i => bit ((labelsAction (M i) (s i)).act (a i) (g i) = b i)) := by
  have hm := h.conjugateRow v g hg (fun i => (a i).val.val) ha
  apply (Principal.equal_num hm hb).congr
  intro i
  apply congrArg bit
  apply propext
  rw [(Principal.LabelStep.row_injective (M i)).eq_iff]
  exact ⟨fun e => Subtype.ext (Subtype.ext e),
    fun e => congrArg (fun z : Labels (M i) (s i) => z.val.val) e⟩

end GI.RAM.First.Quartic.Inflation.Affine.Data
