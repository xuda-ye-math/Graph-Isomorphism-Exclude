module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilJob
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Blocks
public import Isomorphism.SingleExponential.Auxiliary.Components.Subfields.Center

@[expose] public section

/-!
# Prime-coordinate layout of a pencil

The first block is the center field. Each following block is a
subspace of the same corner. The only coordinate changes needed
for the blocks are their given inclusion matrices and solutions
of the corresponding injective linear systems.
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

structure Layout where
  p : ℕ
  [prime : Fact p.Prime]
  C : Type
  [ring : Ring C]
  [simple : IsSimpleRing C]
  [algebra : Algebra (ZMod p) C]
  n : ℕ
  b : Basis (Fin n) (ZMod p) C
  k : ℕ
  V : Fin k → Submodule (Subalgebra.center (ZMod p) C) C
  m : ℕ
  r : ∀ j, Basis (Fin m) (ZMod p) (V j)

namespace Layout

attribute [instance] prime ring simple algebra

variable (a : Layout)

abbrev K := Subalgebra.center (ZMod a.p) a.C
abbrev D := a.K × (∀ j, a.V j)
abbrev e := (scalarBasis a.b).2
abbrev length := (scalarBasis a.b).1 + a.k * a.m
abbrev d := blockBasis (K := a.K) (V := fun j => a.V j) a.e a.r
abbrev column (j : Fin a.k) := ((a.V j).restrictScalars (ZMod a.p)).subtype
abbrev scalars := RuleBasis.scalars (ZMod a.p) a.K a.D

variable {α β : Type} {Γ : Context α} {Δ : Context β}

structure Read (Γ : Context α) (a : α → Layout) : Prop where
  ambient : Nonunit.Visible Γ (fun i => (a i).b)
  count : Num Γ (fun i => (a i).k)
  size : Num Γ (fun i => (a i).m)
  block : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (a (e i)).k, Num Δ (fun i => (j i).val) →
      Map Δ (fun i => (a (e i)).r (j i)) (fun i => (a (e i)).b)
        (fun i => (a (e i)).column (j i))

namespace Read

variable {a : α → Layout} (h : Read Γ a)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) : Read Δ (fun i => a (e i)) where
  ambient := h.ambient.weaken f
  count := h.count.weaken f
  size := h.size.weaken f
  block t := h.block (e := e ∘ _) ⟨t.port ∘ f.port, fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem liftFin (n : α → ℕ) : Read (Γ.bindFin n) (fun i => a i.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem atRow (j : ∀ i, Fin (a i).k) (hj : Num Γ (fun i => (j i).val)) :
    Map Γ (fun i => (a i).r (j i)) (fun i => (a i).b) (fun i => (a i).column (j i)) :=
  h.block (e := id) ⟨id, fun _ _ => rfl⟩ j hj

theorem fieldMap :
    Map Γ (fun i => (a i).e) (fun i => (a i).b)
      (fun i => (a i).K.val.toLinearMap) :=
  Subfields.centerSubbasis h.ambient

theorem field : Nonunit.Visible Γ (fun i => (a i).e) :=
  restricted h.ambient (fun i => (a i).K.val) (fun _ => Subtype.val_injective) h.fieldMap

theorem space : Shown Γ (fun i => (a i).d) :=
  Blocks.shown (K := fun i => (a i).K) (V := fun i j => (a i).V j)
    (fun i => (a i).e) (fun i => (a i).r) h.fieldMap.source h.count h.size

variable (x : ∀ i, (a i).D)

theorem pack (hx : Word Γ (fun i => vector (a i).e (x i).1))
    (hv : Word (Γ.bindFin fun i => (a i).k)
      (fun z => vector (a z.1).b ((x z.1).2 z.2).val)) :
    Word Γ (fun i => vector (a i).d (x i)) := by
  let k := fun i => (a i).k
  exact Blocks.pack (K := fun i => (a i).K) (V := fun i j => (a i).V j)
    (fun i => (a i).e) (fun i => (a i).r) h.count h.size x hx
    (((h.liftFin k).atRow Sigma.snd (Num.finIndex Γ k)).back
      (fun _ => Subtype.val_injective) (fun z => (x z.1).2 z.2) hv)

variable (hx : Word Γ (fun i => vector (a i).d (x i)))
include hx

theorem head : Word Γ (fun i => vector (a i).e (x i).1) :=
  Blocks.head (K := fun i => (a i).K) (V := fun i j => (a i).V j)
    (fun i => (a i).e) (fun i => (a i).r) h.fieldMap.source x hx

theorem get (j : ∀ i, Fin (a i).k) (hj : Num Γ (fun i => (j i).val)) :
    Word Γ (fun i => vector (a i).b ((x i).2 (j i)).val) :=
  (h.atRow j hj).apply _ (Blocks.get (K := fun i => (a i).K)
    (V := fun i j => (a i).V j) (fun i => (a i).e) (fun i => (a i).r)
    h.fieldMap.source h.size x hx j hj)

end Read

end Layout

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
