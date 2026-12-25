module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleForms

@[expose] public section

/-!
# Visible operations on the space of native linear maps
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob.Visible

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

variable {α : Type} {Γ : Formula.Context α} {j : α → RuleJob} (h : Visible Γ j)
include h

theorem evaluateAtPoint :
    Map Γ (fun i => (j i).v) (fun i => (j i).c)
      (fun i => (j i).anchor.read.restrictScalars (ZMod (j i).p)) := by
  let d := fun i => (j i).width
  refine ⟨h.shown,h.inclusion.target,h.shown.collect _ _ ?_⟩
  exact (h.liftFin d).evaluate (fun z => (j z.1).v z.2)
    ((h.shown.liftFin d).entry Sigma.snd (Num.finIndex Γ d)) _ (h.point.liftFin d)

theorem postForm (f : ∀ i, (j i).V)
    (hf : Word Γ (fun i => vector (j i).v (f i)))
    (a : ∀ i, (j i).C) (ha : Word Γ (fun i => vector (j i).c (a i))) :
    Word Γ (fun i => vector (j i).v ((j i).anchor.right (f i) (a i))) := by
  apply h.packForm
  refine ⟨h.space,h.inclusion.target,h.space.collect _ _ ?_⟩
  let n := fun i => (j i).n
  exact (h.ring.liftFin n).mul _ _
    (((h.unroll f hf).liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)) (ha.liftFin n)

theorem preForm (f : ∀ i, (j i).V)
    (hf : Word Γ (fun i => vector (j i).v (f i)))
    (a : ∀ i, (j i).C) (ha : Word Γ (fun i => vector (j i).c (a i))) :
    Word Γ (fun i => vector (j i).v ((j i).anchor.left (f i) (a i))) := by
  apply h.packForm
  refine ⟨h.space,h.inclusion.target,h.space.collect _ _ ?_⟩
  let n := fun i => (j i).n
  exact (h.ring.liftFin n).mul _ _ (ha.liftFin n)
    (((h.unroll f hf).liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))

theorem postAt (a : ∀ i, (j i).C) (ha : Word Γ (fun i => vector (j i).c (a i))) :
    Word Γ (fun i => vector (rowEndBasis (j i).v)
      (actionOver (ZMod (j i).p) (j i).anchor.post (a i))) := by
  let d := fun i => (j i).width
  refine h.shown.pack _ (h.shown.collect _ _ ?_)
  exact (h.liftFin d).postForm (fun z => (j z.1).v z.2)
    ((h.shown.liftFin d).entry Sigma.snd (Num.finIndex Γ d)) _ (ha.liftFin d)

theorem preAt (a : ∀ i, (j i).Cᵐᵒᵖ) (ha : Word Γ (fun i => vector (j i).opposite (a i))) :
    Word Γ (fun i => vector (rowEndBasis (j i).v)
      (actionOver (ZMod (j i).p) (j i).anchor.pre (a i))) := by
  let d := fun i => (j i).width
  refine h.shown.pack _ (h.shown.collect _ _ ?_)
  have hu := ha.congr fun i => unop_vector (j i).c (a i)
  exact (h.liftFin d).preForm (fun z => (j z.1).v z.2)
    ((h.shown.liftFin d).entry Sigma.snd (Num.finIndex Γ d)) _ (hu.liftFin d)

theorem display :
    AnchorRAM.Display Γ (fun i => (j i).anchor) (fun i => (j i).v) (fun i => (j i).c) := by
  have b := h.inclusion.target
  have b' : Shown Γ (fun i => (j i).opposite) := ⟨b.prime,b.size⟩
  let m := fun i => (j i).m
  refine ⟨h.ring,h.evaluateAtPoint,⟨b,h.shown.endBasis,b.collect _ _ ?_⟩,
    ⟨b',h.shown.endBasis,b'.collect _ _ ?_⟩⟩
  · exact (h.liftFin m).postAt (fun z => (j z.1).c z.2)
      ((b.liftFin m).entry Sigma.snd (Num.finIndex Γ m))
  exact (h.liftFin m).preAt (fun z => (j z.1).opposite z.2)
    ((b'.liftFin m).entry Sigma.snd (Num.finIndex Γ m))

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob.Visible
