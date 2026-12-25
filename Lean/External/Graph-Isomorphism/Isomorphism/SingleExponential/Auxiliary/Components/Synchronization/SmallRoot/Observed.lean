module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.SmallRoot.Observe

@[expose] public section

/-!
# Reading center data and smaller jobs from a known outcome

The center algebras use the displayed basis already supplied to
the procedure. Read the kernel columns, target and arbitrary
transport columns at the requested point. For a cut, reassemble
the smaller input directly from its degree, budget and payload.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.AnchorRAM

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Operators
open GI.FiniteAlgebra GI.Position.Batches Module BasisRAM MulOpposite
open Recursion Adaptive TreeWire GI.Position.Equalizer

namespace Moving

open GI.Position.Batches First.Affine.Chart

open GI.Position.BudgetTest Affine.Principal

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β}
    {G H K C V : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, Field (K i)] [∀ i, Ring (C i)] [∀ i, Algebra (K i) (C i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {p n m s u : α → ℕ} [∀ i, Fact (p i).Prime]
    [∀ i, Algebra (ZMod (p i)) (K i)] [∀ i, Algebra (ZMod (p i)) (C i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {B : ∀ i, Coefficients (K i) (H i) (C i)} {P : ∀ i, Anchor (B i) (V i)}
    {ρ : ∀ i, RightAction (G i) (Fin (u i))} {A : ∀ i, Chart (ρ i) (H i)}
    {x y : ∀ i, Fin (u i) → V i}

namespace Observed

variable {π : ∀ i, G i →* Perm (s i)} {v : ∀ i, H i →* Perm (s i)}
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (C i)}
    {z : ∀ i, Outcome (A i) (P i) (x i) (y i) (s i) (n i) (p i)}
    (h : Observed Γ π v c z)
include h

variable (Q : ∀ i, Question (P i))

omit h in
private theorem bindReindex {k : α → ℕ} {u : (Σ i, Fin (k i)) → Bits}
    (e : β → α) (h : Word (Γ.bindFin k) u) :
    Word ((Γ.reindex e).bindFin fun i => k (e i)) (fun z => u ⟨e z.1,z.2⟩) :=
  h.weaken (e := fun z : Σ i, Fin (k (e i)) => ⟨e z.1,z.2⟩) ⟨id,fun k i => by cases k <;> rfl⟩

theorem cut (strict : ∀ i, (A i).joint (Q i) (x i) (y i) ≠ Set.univ)
    (W : ∀ i, Queries (Q i) (x i) (y i) (s i) (n i) (p i))
    (he : ∀ i, z i = .cut (Q i) (strict i) (W i)) :
    Executable Γ v W := by
  refine ⟨h.cutWord Q strict W he (fun _ k => k.count),?_,?_⟩
  · intro β Δ e f a b ha hb j hj
    let job := fun i => (W (e i)).job (a i) (b i) (j i)
    have d : Num Δ (fun i => (job i).degree) := by
      apply (h.weaken f).cutWord (fun i => Q (e i)) (fun i => strict (e i))
        (fun i => W (e i)) (fun i => he (e i))
      intro γ g k
      exact (k.submit (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i)) (fun i => b (g i))
        (ha.reindex g) (hb.reindex g) (fun i => j (g i)) (hj.reindex g)).2.1
    have budget : Num Δ (fun i => 2 ^ (job i).degree) := by
      apply (h.weaken f).cutWord (fun i => Q (e i)) (fun i => strict (e i))
        (fun i => W (e i)) (fun i => he (e i))
      intro γ g k
      exact (k.submit (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i)) (fun i => b (g i))
        (ha.reindex g) (hb.reindex g) (fun i => j (g i)) (hj.reindex g)).2.2
    refine ⟨Double.Display.read ⟨d,budget,?_⟩,d,budget⟩
    apply (h.weaken f).cutWord (fun i => Q (e i)) (fun i => strict (e i))
      (fun i => W (e i)) (fun i => he (e i))
    intro γ g k
    exact (k.submit (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i)) (fun i => b (g i))
      (ha.reindex g) (hb.reindex g) (fun i => j (g i)) (hj.reindex g)).1.payload
  intro β Δ e f a b ha hb t archive
  apply (h.weaken f).cutWord (fun i => Q (e i)) (fun i => strict (e i))
    (fun i => W (e i)) (fun i => he (e i))
  intro γ g k
  exact k.combine (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i)) (fun i => b (g i))
    (ha.reindex g) (hb.reindex g) (fun i => t (g i))
    (bindReindex g archive)

theorem proper (R : ∀ i, Relaxation (A i) (Q i) (x i) (y i))
    (he : ∀ i, z i = .proper (Q i) (R i)) :
    AtCenters Γ π c R := by
  constructor
  intro β Δ e f a ha
  have b := h.algebra.weaken f
  have u : Shown Δ (fun i => c (e i)) := ⟨b.prime,b.size⟩
  refine ⟨b,⟨⟨b.prime,?_⟩,u,?_⟩,?_,?_⟩
  · apply (h.weaken f).properWord (fun i => Q (e i)) (fun i => R (e i)) (fun i => he (e i))
    intro γ g k
    exact (k.get (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i))
      (ha.reindex g)).kernel.source.size
  · apply (h.weaken f).properWord (fun i => Q (e i)) (fun i => R (e i)) (fun i => he (e i))
    intro γ g k
    exact (k.get (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i))
      (ha.reindex g)).kernel.images
  · apply (h.weaken f).properWord (fun i => Q (e i)) (fun i => R (e i)) (fun i => he (e i))
    intro γ g k
    exact (k.get (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (g i)) (ha.reindex g)).target
  intro γ Λ d j g hg
  refine ⟨?_,⟨u.weaken j,u.weaken j,?_⟩⟩
  · apply ((h.weaken f).weaken j).properWord (fun i => Q (e (d i)))
      (fun i => R (e (d i))) (fun i => he (e (d i)))
    intro ε l k
    have w := k.get (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (d (l i)))
      ((ha.weaken j).reindex l)
    exact (w.atLabel (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => g (l i))
      (Word.reindex hg l)).1
  apply ((h.weaken f).weaken j).properWord (fun i => Q (e (d i)))
    (fun i => R (e (d i))) (fun i => he (e (d i)))
  intro ε l k
  have w := k.get (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => a (d (l i)))
    ((ha.weaken j).reindex l)
  exact (w.atLabel (e := id) ⟨id,fun _ _ => rfl⟩ (fun i => g (l i))
    (Word.reindex hg l)).2.images

end Observed
end Moving
end GI.RAM.Auxiliary.SingleExponential.AnchorRAM
