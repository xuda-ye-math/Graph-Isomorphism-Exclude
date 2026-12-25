module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Twist
public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Batched

@[expose] public section

/-!
# A displayed transitive endpoint family

A row number supplies the parent center, the preserving algebra and
the identity transfer. For each displayed label the same query supplies
its prescribed source correction. The family lift evaluator separately
recovers the corner motion and its composition correction.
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

variable [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

structure AtLeaf (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d)
    (j : ∀ i, (A i).Index) : Prop where
  center : Word Γ (fun i => vector (q i).ambient.2 ((A i).c (j i)).val.val)
  kernel : Subbasis Γ (fun i => ((q i).localBasis d ((A i).c (j i))).2)
    (fun i => ((A i).rules.K (j i)).toSubmodule)
  transfer : Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
    ((A i).rules.V (j i)).val)

structure Listed (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (d : Hand) (A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d) : Prop where
  known : Known Γ q
  action : CoverRAM.Action Γ (fun i => (q i).u) (fun i => (A i).action)
  leaf : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (A (e i)).Index, Num Δ (fun i => (j i).val) →
      AtLeaf Δ (fun i => q (e i)) d (fun i => A (e i)) j
  label : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (A (e i)).Index, Num Δ (fun i => (j i).val) →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => (q (e i)).u (g i)) →
      Word Δ (fun i => vector ((q (e i)).localBasis d ((A (e i)).c (j i))).2
        ((A (e i)).rules.U (j i) (g i)).val)

namespace Listed

variable (h : Listed Γ q d A)
include h

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Listed Δ (fun i => q (e i)) d (fun i => A (e i)) where
  known := h.known.weaken f
  action := h.action.weaken f
  leaf t := h.leaf (e := e ∘ _) ⟨t.port ∘ f.port,fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩
  label t := h.label (e := e ∘ _) ⟨t.port ∘ f.port,fun j i =>
    (t.value (f.port j) i).trans (f.value j _)⟩

theorem reindex (e : β → α) : Listed (Γ.reindex e) (fun i => q (e i)) d (fun i => A (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem liftFin (n : α → ℕ) : Listed (Γ.bindFin n) (fun i => q i.1) d (fun i => A i.1) :=
  h.weaken ⟨some,fun _ _ => rfl⟩

theorem atRow (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) : AtLeaf Γ q d A j :=
  h.leaf (e := id) ⟨id,fun _ _ => rfl⟩ j hj

theorem source (j : ∀ i, (A i).Index) (hj : Num Γ (fun i => (j i).val)) (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i))) :
    Word Γ (fun i => vector ((q i).localBasis d ((A i).c (j i))).2
      ((A i).rules.U (j i) (g i)).val) :=
  h.label (e := id) ⟨id,fun _ _ => rfl⟩ j hj g hg

end Listed
end GI.RAM.Auxiliary.SingleExponential.Components
