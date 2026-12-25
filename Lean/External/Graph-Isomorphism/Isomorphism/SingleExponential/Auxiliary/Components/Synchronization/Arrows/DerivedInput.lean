module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Home

@[expose] public section

/-!
# The displayed automorphism matrices of derived generators
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.Derived
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate
open GI.FiniteAlgebra.Transport

theorem Arrows.imageList {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V H : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)} (l : ∀ i, List (H i))
    (T : ∀ i, H i → RowEnd (ZMod (p i)) (V i))
    (hl : Num Γ (fun i => (l i).length))
    (h : BasisRAM.Map (Γ.bindFin fun i => (l i).length) (fun z => b z.1)
        (fun z => b z.1) (fun z => (T z.1 ((l z.1).get z.2)).unop)) :
    Word Γ (fun i => matrix (rowEndBasis (b i)) ((l i).map (T i))) :=
  list_map (l := l) (b := fun i => rowEndBasis (b i)) (f := T) hl
    (h.source.pack (fun z => T z.1 ((l z.1).get z.2)) h.images)

namespace Listed

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}
    (h : Listed Γ q d A)
include h

theorem homeDerived (l : ∀ i, List (commutator (home (A i))))
    (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map (ShortRAM.action (smallAction (A i) (q i).π) (q i).D)))
    (hb : Num Γ (fun i => 2 ^ Fintype.card (X i))) :
    EscapeRAM.Input Γ (fun i => (q i).D) (fun i => smallAction (A i) (q i).π)
      (fun i => derivedAction (A i).rules (A i).first) l
      (fun i => (opBasis ((q i).localBasis d ((A i).c (A i).first)).2
        ((A i).rules.K (A i).first)).2) := by
  have z := h.atRow (fun i => (A i).first) (Num.const Γ 0)
  have a := (h.known.toView.localCorner d (fun i => (A i).c (A i).first) z.center).algebra
  have v := h.homeOperators
  have alg := restricted a (fun i => (operators ((A i).rules.K (A i).first)).val)
    (fun _ => Subtype.val_injective) v
  refine ⟨fun i => smallFaithful (A i) (q i).π (q i).inj, hl, h.known.degree, hb, alg, hg, ?_⟩
  let k := fun i => (l i).length
  let u := fun i => ShortRAM.action (smallAction (A i) (q i).π) (q i).D
  let b := fun i => (opBasis ((q i).localBasis d ((A i).c (A i).first)).2
    ((A i).rules.K (A i).first)).2
  have n := Atom.Probe.count (l := l) (f := fun i => u i) hg
  have g := Atom.Probe.entries (l := l) (f := fun i => u i) hg h.known.degree
  have t := (h.liftFin k).homeAction (fun j => ((l j.1).get j.2).val) g
  let T := fun i (g : commutator (home (A i))) =>
    MulOpposite.op (stabilizerAction (A i).rules (A i).first g.val).toLinearMap
  have w := Arrows.imageList (b := b) l T n t
  exact w

end Listed

end GI.RAM.Auxiliary.SingleExponential.Components
