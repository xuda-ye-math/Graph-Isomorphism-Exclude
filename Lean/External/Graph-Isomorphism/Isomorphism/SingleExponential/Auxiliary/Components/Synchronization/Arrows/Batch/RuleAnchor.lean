module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleDisplay

@[expose] public section

/-!
# The induced action on operator rules in the supplied label order
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob.Visible

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra Module BasisRAM MulOpposite
open First.Quartic.Inflation.Affine.Mixed GI.Auxiliary.SingleExponential
open GI.Auxiliary.SingleExponential.Operators GI.Position.Batches GI.Auxiliary.Projection
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

private theorem imageRows {α : Type} {Γ : Formula.Context α}
    {p n : α → ℕ} [∀ i, Fact (p i).Prime] {X V : α → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    (h : Shown Γ b) (l : ∀ i, List (X i)) (f : ∀ i, X i → V i)
    (hl : Word Γ (fun i => matrix (b i) ((l i).map (f i)))) :
    Word (Γ.bindFin fun i => (l i).length)
      (fun z => vector (b z.1) (f z.1 ((l z.1).get z.2))) := by
  let d := fun i => (l i).length
  have go := (h.liftFin d).image (X := fun z => X z.1) (l := fun z => l z.1)
    (fun z x => f z.1 x) (hl.liftFin d) (fun z => z.2) (Num.finIndex Γ d)
  exact go

variable {α : Type} {Γ : Formula.Context α} {j : α → RuleJob} (h : Visible Γ j)
include h

theorem inverse (g : ∀ i, (j i).G)
    (hg : Word Γ (fun i => vector (rowEndBasis (j i).b) ((j i).action (g i)))) :
    Map Γ (fun i => (j i).b) (fun i => (j i).b)
      (fun i => ((j i).action (g i)⁻¹).unop) := by
  have inv := BasisRAM.inverse h.space.endRing
    (fun i => (Semi.ofLinear (j i).P.action).prime (j i).p (g i)) hg
  have hv : Word Γ (fun i => vector (rowEndBasis (j i).b) ((j i).action (g i)⁻¹)) := by
    refine inv.congr fun i => ?_
    rw [← map_inv]
    rfl
  exact ⟨h.space,h.space,h.space.unpack _ hv⟩

theorem translate (g : ∀ i, (j i).G)
    (hg : Word Γ (fun i => vector (rowEndBasis (j i).b) ((j i).action (g i))))
    (f : ∀ i, (j i).V)
    (hf : Word Γ (fun i => vector (j i).v (f i))) :
    Word Γ (fun i => vector (j i).v ((j i).anchor.ρ.act (g i) (f i))) :=
  h.packForm (fun i => (j i).anchor.ρ.act (g i) (f i))
    ((h.inverse g hg).thenMap (h.unroll f hf))

theorem atLabel (g : ∀ i, (j i).G)
    (hg : Word Γ (fun i => vector (rowEndBasis (j i).b) ((j i).action (g i)))) :
    Word Γ (fun i => vector (rowEndBasis (j i).v)
      ((j i).anchor.ρ.prime (j i).p (g i)).val) := by
  let d := fun i => (j i).width
  refine h.shown.pack _ (h.shown.collect _ _ ?_)
  exact (h.liftFin d).translate (fun z => g z.1) (hg.liftFin d)
    (fun z => (j z.1).v z.2) ((h.shown.liftFin d).entry Sigma.snd (Num.finIndex Γ d))

theorem generator :
    Word (Γ.bindFin fun i => (j i).l.length) (fun z =>
      vector (rowEndBasis (j z.1).b) ((j z.1).action ((j z.1).l.get z.2))) :=
  imageRows h.space.endBasis (fun i => (j i).l) (fun i => (j i).action) h.action

theorem actions : Word Γ (fun i => matrix (rowEndBasis (j i).v)
    ((j i).l.map fun g => ((j i).anchor.ρ.prime (j i).p g).val)) := by
  let d := fun i => (j i).l.length
  have hd : Num Γ d := h.labels.count.congr fun _ => List.length_map _
  exact list_map (X := fun i => (j i).G) (l := fun i => (j i).l)
    (b := fun i => rowEndBasis (j i).v)
    (f := fun i g => ((j i).anchor.ρ.prime (j i).p g).val) hd
    ((h.liftFin d).atLabel (fun z => (j z.1).l.get z.2) h.generator)

theorem presented :
    AnchorRAM.Presented Γ (fun i => (j i).anchor) (fun i => (j i).v) (fun i => (j i).c)
      (fun i => (j i).u) (fun i => (j i).l) :=
  ⟨h.display,fun i => (j i).faithful,fun i => (j i).top,h.degree,h.labels,h.actions⟩

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.RuleJob.Visible
