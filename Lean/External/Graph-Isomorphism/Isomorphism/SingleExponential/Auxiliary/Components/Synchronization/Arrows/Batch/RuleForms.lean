module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleInput

@[expose] public section

/-!
# Solving the field-linearity equations from prime coordinates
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

theorem equationAt (f : ∀ i, (j i).D →ₗ[ZMod (j i).p] (j i).C)
    (hf : Map Γ (fun i => (j i).b) (fun i => (j i).c) f)
    (a : ∀ i, (j i).K) (ha : Word Γ (fun i => vector (j i).e (a i))) :
    Map Γ (fun i => (j i).b) (fun i => (j i).c) (fun i => RuleBasis.difference (f i) (a i)) := by
  refine ⟨h.space,h.inclusion.target,h.space.collect _ _ ?_⟩
  let n := fun i => (j i).n
  have e := (h.space.liftFin n).entry Sigma.snd (Num.finIndex Γ n)
  have l := (hf.liftFin n).apply _ ((h.space.liftFin n).eval _ ((h.scalars.apply a ha).liftFin n) _ e)
  have r := (h.ring.liftFin n).mul _ _ ((h.inclusion.apply a ha).liftFin n) ((hf.liftFin n).apply _ e)
  exact Elimination.sub_row (h.space.prime.liftFin n) l r

theorem systemAt (f : ∀ i, (j i).D →ₗ[ZMod (j i).p] (j i).C)
    (hf : Map Γ (fun i => (j i).b) (fun i => (j i).c) f) :
    Map Γ (fun i => (j i).e) (fun i => RuleBasis.maps (j i).b (j i).c)
      (fun i => RuleBasis.difference (K := (j i).K) (f i)) := by
  let k := fun i => (j i).k
  have b := h.inclusion.source
  refine ⟨b,h.maps,b.collect _ _ ?_⟩
  exact ((h.liftFin k).equationAt (fun z => f z.1) (hf.liftFin k)
    (fun z => (j z.1).e z.2) ((b.liftFin k).entry Sigma.snd (Num.finIndex Γ k))).packed

theorem systemVector (f : ∀ i, (j i).D →ₗ[ZMod (j i).p] (j i).C)
    (hf : Word Γ (fun i => vector (RuleBasis.maps (j i).b (j i).c) (f i))) :
    Word Γ (fun i => vector (V := (j i).K →ₗ[ZMod (j i).p] (j i).D →ₗ[ZMod (j i).p] (j i).C)
      (RuleBasis.system (j i).e (j i).b (j i).c) (RuleBasis.equations (f i))) :=
  (h.systemAt f (h.space.linearMap h.inclusion.target f hf)).packed

theorem equations : Map (W := fun i => (j i).K →ₗ[ZMod (j i).p] (j i).D →ₗ[ZMod (j i).p] (j i).C)
    Γ (fun i => RuleBasis.maps (j i).b (j i).c)
    (fun i => RuleBasis.system (j i).e (j i).b (j i).c) (fun _ => RuleBasis.equations) := by
  let d := fun i => (j i).m * (j i).n
  refine ⟨h.maps,h.tests,h.maps.collect _ _ ?_⟩
  exact (h.liftFin d).systemVector (fun z => RuleBasis.maps (j z.1).b (j z.1).c z.2)
    ((h.maps.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

theorem rows : Word Γ (fun i => matrix (RuleBasis.maps (j i).b (j i).c)
    (RuleBasis.rows (j i).e (j i).b (j i).c)) :=
  h.equations.fiber (fun _ => []) (Elimination.empty _)

theorem forms : Map Γ (fun i => (j i).v)
    (fun i => RuleBasis.maps (j i).b (j i).c)
    (fun i => RuleBasis.incl (ZMod (j i).p) (j i).K (j i).D (j i).C) := by
  have h' := h.maps.embedded
    (fun i => (RuleBasis.incl (ZMod (j i).p) (j i).K (j i).D (j i).C).range) _
    (fun i => RuleBasis.span (j i).e (j i).b (j i).c) h.rows
  refine ⟨⟨h.space.prime,h'.source.size⟩,h.maps,h'.images.congr ?_⟩
  intro i
  rw [columns_eq,columns_eq]
  apply congrArg (matrix (RuleBasis.maps (j i).b (j i).c))
  exact List.map_congr_left fun a _ => (RuleBasis.native_apply (j i).e (j i).b (j i).c a).symm

theorem shown : Shown Γ (fun i => (j i).v) := h.forms.source

theorem unroll (f : ∀ i, (j i).V)
    (hf : Word Γ (fun i => vector (j i).v (f i))) :
    Map Γ (fun i => (j i).b) (fun i => (j i).c)
      (fun i => (f i).restrictScalars (ZMod (j i).p)) :=
  h.space.linearMap h.inclusion.target _ (h.forms.apply f hf)

theorem packForm (f : ∀ i, (j i).V)
    (hf : Map Γ (fun i => (j i).b) (fun i => (j i).c)
      (fun i => (f i).restrictScalars (ZMod (j i).p))) :
    Word Γ (fun i => vector (j i).v (f i)) :=
  h.forms.back (fun _ => RuleBasis.injective) f hf.packed

theorem source : Word Γ (fun i => vector (j i).v (j i).P.left) :=
  h.packForm (fun i => (j i).P.left) h.left

theorem target : Word Γ (fun i => vector (j i).v (j i).P.right) :=
  h.packForm (fun i => (j i).P.right) h.right

theorem evaluate (f : ∀ i, (j i).V)
    (hf : Word Γ (fun i => vector (j i).v (f i)))
    (x : ∀ i, (j i).D) (hx : Word Γ (fun i => vector (j i).b (x i))) :
    Word Γ (fun i => vector (j i).c (f i (x i))) :=
  (h.unroll f hf).apply x hx

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob.Visible
