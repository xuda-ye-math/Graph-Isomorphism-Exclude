module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Physical
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Relax

@[expose] public section

/-!
# Bounded RAM iteration of the upward scan

The iteration context contains the original input and one current
record. Each step obtains the relaxation from that record and the
original group data. The row bound is independent of the iteration
number.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.RAM.Quartic.Aligned.Common

open GI.Auxiliary.SingleExponential.Components.Synchronization


namespace Cursor

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    [∀ i, DecidableEq (G i)] {hs : ∀ i, 1 ≤ Fintype.card (X i)}

theorem Read.tested {z : ∀ i, Cursor (q i) (A i) (hs i)}
    (g : Read z Γ) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) : Tested Γ z :=
  g.rows.relax (fun i => (z i).below.lin) hb

theorem lastWord (h : Listed Γ q d A) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (lin : ∀ i, (A i).Linear) :
    Word Γ (fun i => (start (q i) (hs i) (lin i)).final.bits) := by
  let z := fun (i : α) (j : ℕ) => (start (q i) (hs i) (lin i)).walk j
  let v := fun i j => (z i j).bits
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun y => v y.1 y.2)
  have hΔ : Listed Δ (fun y => q y.1) d (fun y => A y.1) :=
    h.weaken ⟨some, fun _ _ => rfl⟩
  have hbΔ : Num Δ (fun y => 2 ^ Fintype.card (X y.1)) :=
    hb.weaken ⟨some, fun _ _ => rfl⟩
  have hold : Word Δ (fun y => v y.1 y.2) := Word.input Δ none
  have recd := read (fun y : α × ℕ => z y.1 y.2) hΔ hbΔ hold
  have next : Word Δ (fun y => v y.1 (y.2 + 1)) :=
    recd.step (recd.tested hbΔ) hold
  exact Word.iterate (v := v) (initial h hb hs lin)
    (treeDepthNum h hb hs largeLevelC (by decide)) next (cap_num h)
    (fun i j _ => (z i j).length)

theorem lastRead (h : Listed Γ q d A) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i)))
    (hs : ∀ i, 1 ≤ Fintype.card (X i)) (lin : ∀ i, (A i).Linear) :
    Read (fun i => (start (q i) (hs i) (lin i)).final) Γ :=
  read _ h hb (lastWord h hb hs lin)

end Cursor

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
