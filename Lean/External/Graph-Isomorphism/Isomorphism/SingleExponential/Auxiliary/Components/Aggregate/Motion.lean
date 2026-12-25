module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Kernel
public import Isomorphism.SingleExponential.Auxiliary.Components.Calibrate

@[expose] public section

/-!
# Corner motion from evaluated lifts

Calibrate once on the original generator list. A queried label then
supplies the actual ambient multiplier for either family. Projecting
an allowed multiplier relative to it gives the coordinate correction,
and conjugating basis elements gives the pullback matrix.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

open Ideals Aggregate

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}

structure Known (Γ : Context α)
    (q : ∀ i, Comparison (p i) (G i) (X i) (W i)) : Prop extends Presented Γ q where
  lift : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ d : Hand, ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => (q (e i)).u (g i)) →
      Word Δ (fun i => vector (q (e i)).ambient.2 (((q (e i)).side d).lift (g i)).val)

theorem Presented.known [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)] (h : Presented Γ q) :
    Known Γ (fun i => (q i).calibrate) := by
  refine ⟨h.calibrate,?_⟩
  intro β Δ e f d g hg
  cases d
  · exact (h.weaken f).calibratedP g hg
  · exact (h.weaken f).calibratedR g hg

namespace Known

variable (h : Known Γ q)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : Known Δ (fun i => q (e i)) where
  toPresented := h.toPresented.weaken f
  lift t := h.lift (e := e ∘ _) ⟨t.port ∘ f.port,fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem atLabel (d : Hand) (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector (q i).ambient.2 (((q i).side d).lift (g i)).val) :=
  h.lift (e := id) ⟨id,fun _ _ => rfl⟩ d g hg

variable [∀ i, Finite (W i)] (d : Hand)
    {z t : ∀ i, ((q i).side d).Center}
    (hz : Word Γ (fun i => vector (q i).ambient.2 (z i).val.val))
    (ht : Word Γ (fun i => vector (q i).ambient.2 (t i).val.val))
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i)))
include hz hg

theorem correction (b : ∀ i, (W i)ˣ)
    (hb : Word Γ (fun i => vector (q i).ambient.2 (b i).val))
    (e : ∀ i, ((q i).side d).allows (g i) (b i)) :
    Word Γ (fun i => vector ((q i).localBasis d (z i)).2
      (((q i).side d).correction (z i) (e i)).val) := by
  have p := inverse h.algebra (fun i => ((q i).side d).lift (g i)) (h.atLabel d g hg)
  have u := (h.toView.localCorner d z hz).inclusion.thenMap (h.toView.side d)
  exact u.back (fun _ => Subtype.val_injective.comp Subtype.val_injective) _
    (h.algebra.mul _ _ (h.algebra.mul _ _ hb p) hz)

include ht in
theorem pull (e : ∀ i, ((q i).side d).labels.act (z i) (g i) = t i) :
    BasisRAM.Map Γ (fun i => ((q i).localBasis d (t i)).2)
      (fun i => ((q i).localBasis d (z i)).2)
      (fun i => (((q i).side d).motion.pull (e i)).toLinearMap) := by
  let n := fun i => ((q i).localBasis d (t i)).1
  have u := (h.toView.localCorner d z hz).inclusion.thenMap (h.toView.side d)
  have v := (h.toView.localCorner d t ht).inclusion.thenMap (h.toView.side d)
  have b := h.atLabel d g hg
  have c := inverse h.algebra (fun i => ((q i).side d).lift (g i)) b
  have a := h.algebra.liftFin n
  refine ⟨v.source,u.source,v.source.collect _ _ ?_⟩
  exact (u.liftFin n).back (fun _ => Subtype.val_injective.comp Subtype.val_injective) _
    (a.mul _ _ (a.mul _ _ (b.liftFin n)
      ((v.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n))) (c.liftFin n))

end Known

end GI.RAM.Auxiliary.SingleExponential.Components
