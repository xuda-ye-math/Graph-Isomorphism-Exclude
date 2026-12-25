module

public import Isomorphism.SingleExponential.Auxiliary.Components.Aggregate.Dispatch

@[expose] public section

/-!
# Displaying the selected branch at a small rectangle

Construct the shared endpoint cover at the observed seed. Full
dimension agreement issues an aggregate prescription. Otherwise
the table answer returns directly on the original labels.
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
variable [∀ i, Finite (W i)] {m : α → ℕ}
variable [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (W i)]

namespace Known

variable (v : Known Γ q) (S : SmallTable.Solver)
    (hb : Num Γ (fun i => 2^(Fintype.card (X i))))
    (f : ∀ i, ¬(q i).full) (d : Hand) (e : ∀ i, (q i).individual)
    (b : ∀ i, Aggregate.loss d ((q i).focus (f i)) ((q i).focusIndex (f i)) (q i).x.val)
    (h : ∀ i, (q i).Capacity (m i))

include v

omit [∀ i, Finite (W i)] [∀ i, Finite (G i)] [∀ i, DecidableEq (G i)] [∀ i, DecidableEq (W i)] in
theorem reindex (g : β → α) : Known (Γ.reindex g) (fun i => q (g i)) :=
  v.weaken ⟨id,fun _ _ => rfl⟩

include hb in
theorem narrow (s : ∀ i, ¬(q i).direct (f i) d) :
    Dispatched Γ q (fun i => (q i).narrow (f i) d (e i) (b i) (h i) S (s i)) := by
  let c := fun i => (q i).cluster (f i) d (e i) (b i) (s i)
  let P := fun i => (c i).pattern.colors = Set.univ
  let a := fun i => (q i).focusIndex (f i)
  have r := v.toPresented.focus f
  have ha := v.toPresented.focusIndex f
  have u := r.deck d a ha v.toPresented hb
  apply Dispatched.branch P (r.colorFull v.toPresented u a ha d c)
  · let g := @Subtype.val α P
    let sem : ∀ i : Subtype P, IsSemisimpleRing ((q (g i)).side d).coeff :=
      fun i => (q (g i)).semisimple d
    have k := (r.reindex g).batched (v.reindex g) (u.weaken (e := g) ⟨id,fun _ _ => rfl⟩)
      (fun i => a (g i)) (ha.reindex g) d (fun i => c (g i)) (fun i => i.property)
    apply Dispatched.congr (Dispatched.selected d _ (fun i : Subtype P =>
      (c (g i)).paid ((q (g i)).localBasis d) i.property
        ((h (g i)).coeff _ d) ((q (g i)).charge (f (g i)) d (h (g i)))) k)
    intro i
    rw [Comparison.narrow]
    rw [dite_eq_left i.property]
  · let g := @Subtype.val α fun i => ¬P i
    have k := (r.reindex g).colorCut (v.toPresented.reindex g)
      (u.weaken (e := g) ⟨id,fun _ _ => rfl⟩) (fun i => a (g i)) (ha.reindex g) d
      (fun i => c (g i)) S (fun i => i.property) (hb.reindex g)
    apply Dispatched.congr (Dispatched.cut (q := fun i => q (g i)) _ k)
    intro i
    rw [Comparison.narrow]
    rw [dite_eq_right i.property]

end Known
end GI.RAM.Auxiliary.SingleExponential.Components
