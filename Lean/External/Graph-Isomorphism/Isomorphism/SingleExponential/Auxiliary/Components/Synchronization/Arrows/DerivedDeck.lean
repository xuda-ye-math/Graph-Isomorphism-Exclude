module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.DerivedDeck
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.BridgeDerived
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Decks

@[expose] public section

/-!
# Computing the deck of field-fixed occurrences

Read the stabilizer generators at the first center and generate
their commutator subgroup in the same faithful labels. The number
of centers gives the remaining factor in the traversal bound.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree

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

theorem derivedDeckDisplay (h : Listed Γ q d A) (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    CoverRAM.Display Γ (fun i => (q i).u)
      (fun i => derivedDeck (A i) (q i).gens (q i).top (q i).u (q i).faithful) := by
  classical
  let H := fun i => centerStab (A i)
  let v := fun i => (q i).u.comp (H i).subtype
  let l := fun i => centerList (A i) (q i).gens (q i).top
  have labels : PermList Γ (fun i => (l i).map (v i)) := by
    apply Word.congr (rootCenterGensWord h)
    intro i
    apply congrArg (Codec.permutation _).list.put
    have e : (l i).map (H i).subtype = rootCenterGens (A i) (q i).gens (q i).top :=
      Covering.inside_map _ _ _
    exact (congrArg (List.map (q i).u) e).symm.trans
      (List.map_map (f := (H i).subtype) (g := (q i).u) (l := l i))
  have count : Num Γ (fun i => (H i).index) :=
    (SmallRoot.centerDeckDisplay h).size.congr fun _ => Deck.index _
  have cap : Num Γ (fun i => 2 ^ (2 * Fintype.card (X i)) * (H i).index) :=
    ((hb.mul hb).mul count).congr fun _ => by rw [two_mul,pow_add]
  refine CoverRAM.build (fun i => (q i).u) (fun i => (q i).faithful)
    (fun i => (q i).gens) (fun i => (q i).top)
    (fun i => (commutator (H i)).map (H i).subtype)
    (fun i => derivedList (A i) (q i).gens (q i).top (q i).u)
    (fun i => derivedList_eq (A i) (q i).gens (q i).top (q i).u (q i).faithful)
    (fun i => derivedIndex (A i) (q i).u (q i).faithful)
    h.known.degree cap h.known.labels ?_
  apply Word.congr (Derived.gensWord v (fun i => (q i).faithful.comp (H i).subtype_injective)
    l h.known.degree labels)
  intro i
  apply congrArg (Codec.permutation _).list.put
  exact (List.map_map (f := (H i).subtype) (g := (q i).u)
    (l := GI.Auxiliary.SingleExponential.Components.Synchronization.Derived.gens
      (v i) (l i))).symm

end GI.RAM.Auxiliary.SingleExponential.Components.Synchronization.Tree
