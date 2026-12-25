module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Tree.Root
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Deck
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot.Decks

@[expose] public section

/-!
# Displaying the decks of the two list tests

The generator lists are the displayed stabilizer lists of the first child
and of its center, with the supplied list appended for the blocks.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization.Tree
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    [∀ i, Finite (W i)] {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    [∀ i, Finite (G i)]

/-- The displayed deck with one row per center. -/
theorem centerDeckDisplay (h : Listed Γ q d A) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => centerDeck (A i) (q i).gens (q i).top) :=
  CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => centerStab (A i))
    (fun i => rootCenterGens (A i) (q i).gens (q i).top)
    (fun i => rootCenterGens_eq (A i) (q i).gens (q i).top)
    (fun i => centerStab_index_le (A i))
    h.known.degree h.action.count h.known.labels
    (GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree.rootCenterGensWord h)

/-- The displayed deck with one row per block of children. -/
theorem blockDeckDisplay (h : Listed Γ q d A) (t : ∀ i, List (G i))
    (ht : PermList Γ (fun i => (t i).map (q i).u)) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => blockDeck (A i) (q i).gens (q i).top (t i)) :=
  CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => leafStab (A i) ⊔ listGroup (t i))
    (fun i => blockList (A i) (q i).gens (t i))
    (fun i => blockList_eq (A i) (q i).gens (q i).top (t i))
    (fun i => block_index_le (A i) (t i))
    h.known.degree h.action.count h.known.labels
    (Word.congr
      ((GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree.rootLeafGensWord h).append
        ht)
      fun _ => congrArg (Codec.permutation _).list.put List.map_append.symm)

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
