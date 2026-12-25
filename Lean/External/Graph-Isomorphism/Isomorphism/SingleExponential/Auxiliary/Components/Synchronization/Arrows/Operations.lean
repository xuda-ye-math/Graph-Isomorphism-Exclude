module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Choose
public import Isomorphism.SingleExponential.Auxiliary.Operators.External
public import Isomorphism.SingleExponential.Auxiliary.Basis.Operators

@[expose] public section

/-!
# Computing a commutant and its transport

The same linear kernel calculation computes the commutant of an algebra
and the centralizer of an arbitrary space of operator tests. Conjugating
the displayed pullback by the source unit gives the operator transport.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Position.Batches Module Formula First First.Image GI.Faithful
open GI.RAM.Quartic GI.FiniteAlgebra First.Quartic.Inflation BasisRAM Ideals Aggregate

namespace Arrows

theorem centralizer_basis {F C : Type} [Field F] [Ring C] [Algebra F C] {n : ℕ}
    (V : Submodule F C) (b : Basis (Fin n) F V) :
    Subalgebra.centralizer F (Set.range fun j => (b j).val) =
      Subalgebra.centralizer F (V : Set C) := by
  ext x
  rw [Subalgebra.mem_centralizer_iff, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    have zero : (commutatorMap F x).comp V.subtype = 0 := by
      apply b.ext
      intro i
      change x * (b i).val - (b i).val * x = 0
      exact sub_eq_zero.mpr (h _ ⟨i, rfl⟩).symm
    intro y hy
    exact (sub_eq_zero.mp (LinearMap.congr_fun zero ⟨y, hy⟩)).symm
  · rintro h _ ⟨i, rfl⟩
    exact h _ (b i).property

variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]
    {C : α → Type} [∀ i, Ring (C i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (C i)}
    {V : ∀ i, Submodule (ZMod (p i)) (C i)}

theorem centralizer (h : Nonunit.Visible Γ b) (hV : Subbasis Γ b V) :
    Subbasis Γ b (fun i => (Subalgebra.centralizer (ZMod (p i)) (V i : Set (C i))).toSubmodule) := by
  let g := fun i j => ((standardBasis (b i) (V i)).2 j).val
  have rows := h.centralRows g (CommonRAM.rows hV)
  refine reduced ⟨h.prime, h.size⟩ _ _ (fun i => ?_) rows
  rw [(centralRows_correct (b i) (g i)).2.2, centralizer_basis]

end Arrows

variable {α : Type} {Γ : Context α} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, Demand (q i).P (q i).R (q i).x.val (q i).y.val d}

theorem Listed.transport (h : Listed Γ q d A)
    (z w : ∀ i, (A i).Index) (hz : Num Γ (fun i => (z i).val))
    (hw : Num Γ (fun i => (w i).val)) (g : ∀ i, G i)
    (hg : Scan.Table Γ (fun i => (q i).u (g i)))
    (e : ∀ i, (A i).action.act (z i) (g i) = w i) :
    BasisRAM.Map Γ (fun i => ((q i).localBasis d ((A i).c (w i))).2)
      (fun i => ((q i).localBasis d ((A i).c (z i))).2)
      (fun i => (carry (A i).rules (e i)).toLinearMap) := by
  let n := fun i => ((q i).localBasis d ((A i).c (w i))).1
  have l := h.atRow z hz
  have a := h.known.pull d l.center (h.atRow w hw).center g hg
    (fun i => path (A i).rules (e i))
  have b := (h.known.toView.localCorner d _ l.center).algebra
  have u := h.source z hz g hg
  have v := inverse b (fun i => (A i).rules.U (z i) (g i)) u
  have t := (a.liftFin n).atBasis Sigma.snd (Num.finIndex Γ n)
  refine ⟨a.source, a.target, a.source.collect _ _ ?_⟩
  exact (b.liftFin n).mul _ _ ((b.liftFin n).mul _ _ (u.liftFin n) t) (v.liftFin n)

end GI.RAM.Auxiliary.SingleExponential.Components
