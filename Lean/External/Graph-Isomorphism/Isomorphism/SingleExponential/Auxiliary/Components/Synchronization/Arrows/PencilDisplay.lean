module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilLayout
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Pencils

@[expose] public section

/-!
# Access to pencil tests in original leaf coordinates

A displayed pencil requires only the original motion and the
coordinate inclusion for each operator space. Both are available
directly from the commutant construction.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, (q i).DemandAt d}
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} {T : ∀ i, Fiber (A i) (c i) (N i) (k i)}
    {B : ∀ i, Pencils (A i) (Fintype.card (X i))}

structure Display (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, (q i).DemandAt d)
    (B : ∀ i, Pencils (A i) (Fintype.card (X i))) : Prop where
  source : Listed Γ q d A
  read : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ z : ∀ i, (A (e i)).Index, Num Δ (fun i => (z i).val) →
      Subbasis Δ (fun i => ((q (e i)).localBasis d ((A (e i)).c (z i))).2)
        (fun i => (B (e i)).T (z i))

theorem display (u : Listed Γ q d A) (lin : ∀ i, (A i).Linear)
    (hr : ∀ i, Ring.jacobson ((A i).rules.K (A i).first) = ⊥)
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    Display Γ q d A (fun i => (q i).pencils d (A i) (lin i) (hr i)) where
  source := u
  read {_ _ e} f := (u.weaken f).pencils (fun i => lin (e i)) (fun i => hr (e i)) (hb.weaken f)

theorem of_visible (v : Visible Γ q d A (fun i => Relaxation.pencil (B i))) :
    Display Γ q d A B := ⟨v.source, v.read⟩

namespace Display

variable (u : Display Γ q d A B)
include u

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Display Δ (fun i => q (e i)) d (fun i => A (e i)) (fun i => B (e i)) where
  source := u.source.weaken f
  read t := u.read (e := e ∘ _) ⟨t.port ∘ f.port, fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem liftFin (n : α → ℕ) :
    Display (Γ.bindFin n) (fun i => q i.1) d (fun i => A i.1) (fun i => B i.1) :=
  u.weaken ⟨some, fun _ _ => rfl⟩

theorem atRow (z : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val)) :
    Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => (B i).T (z i)) :=
  u.read (e := id) ⟨id, fun _ _ => rfl⟩ z hz

theorem size : Num Γ (fun i => width (q i) (A i) (B i)) := by
  have b := u.atRow (fun i => (A i).first) (Num.const _ 0)
  exact b.source.size.congr fun i => (Fintype.card_fin _).symm.trans
    (finrank_eq_card_basis (standardBasis ((q i).localBasis d ((A i).c (A i).first)).2
      ((B i).T (A i).first)).2).symm

variable (f : FiberRead Γ q d A c N k T)
include f

theorem block (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Map Γ (fun i => (Here q A T B i).r (j i))
      (fun i => (Here q A T B i).b) (fun i => (Here q A T B i).column (j i)) := by
  have r := u.atRow (fun i => (T i).z (j i)) (f.atRow j hj)
  have b := blocks (B := B) (T := T) (q := q) j r
  refine ⟨⟨b.source.prime, u.size⟩, b.target, b.images.congr fun i => ?_⟩
  exact (resize_rows ((q i).localBasis d (c i)).2
    (((T i).block (B i) (j i)).restrictScalars (ZMod (p i))) ((T i).uniform (B i) (j i))).symm

theorem coordinates (hk : ∀ i, 0 < k i) : Layout.Read Γ (Here q A T B) where
  ambient := (u.source.known.toView.localCorner d c
    (FiberRead.centerWord q A T u.source f hk)).algebra
  count := f.count
  size := u.size
  block t := (u.weaken t).block (f.weaken t)

end Display

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
