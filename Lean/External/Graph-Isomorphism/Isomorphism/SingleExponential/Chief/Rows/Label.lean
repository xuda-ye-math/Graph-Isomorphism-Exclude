module

public import Isomorphism.SingleExponential.Chief.Complement
public import GITheory.Bound.SingleExponential.Scale
public import Isomorphism.Enumeration.Chief.Active.Projector

@[expose] public section

/-!
# Observable projectors for the active labels

The recognized branch reads a retained subset. On the other branch
the identity quotient is represented by the entire active algebra.
The same linear system is used for both.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open GI.RAM.First.Affine.Chart
open scoped Classical

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief} (h : Layers Γ u x C)
    [∀ i, Nontrivial (M i).V]

variable (a : ∀ i, (C i).activeSlots) (ha : Spectral.At Γ (fun i => (C i).activeRows) a)

open GI.SingleExponential GI.FiniteAlgebra Module

variable (nd : Num Γ d)
    (main : ∀ _ : α, GI.CFSG.Factors) (hl : ∀ i, (C i).needsLetters (a i))


variable (l : ∀ i, (((C i).simpleSlots (main i)).pieces (a i)).I)
    (vis : VisibleLabel Γ C main a l)

include h ha nd vis

theorem activeSpaceAt : Word Γ (fun i => Elimination.rows (M i).coords.endomorphisms.tests
    ((C i).activeSpace (main i) (a i) (l i))) := by
  let t := fun i => (C i).needsLetters (a i)
  apply cases_word (h.hasLetters a ha nd)
  · let e := @Subtype.val α t
    let inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    let B := fun z : {i // t i} =>
      ((((C z.val).simpleSlots (main z.val)).optional (a z.val)).read z.property (l z.val)).val
    have hB : VisibleSubset (Γ.reindex e)
        (n := fun z => (C z.val).letterCount (a z.val) (main z.val) z.property) B := by
      intro β Δ f r v hv
      exact vis (fun w => e (f w)) ⟨r.port,r.value⟩ (fun w => (f w).property) v hv
    have hw' := (h.weaken inc).fixedKernel (fun z => a z.val)
      (ha.weaken inc) (nd.reindex e)
      (fun z => main z.val) (fun z => z.property) B hB
    apply hw'.congr
    intro z
    rw [Frame.Chief.activeSpace,dite_eq_left z.property]
  · let e := @Subtype.val α (fun i => ¬ t i)
    apply ((h.activeAlgebra a ha).reindex e).congr
    intro z
    rw [Frame.Chief.activeSpace,dite_eq_right z.property]
    rfl

theorem activeProjectAt : Word Γ (fun i => Elimination.row (M i).coords.endomorphisms.tests
    (((C i).activeProject (main i) (a i) (l i)).restrictScalars (ZMod (p i)))) := by
  have hs := h.activeSpaceAt a ha nd main l vis
  apply (h.data.projector (fun i => (C i).activeSpace (main i) (a i) (l i)) hs).congr
  intro i
  rw [Frame.Chief.activeProject_read]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan.Layers

end
