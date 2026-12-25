module

public import Isomorphism.SingleExponential.Subset.Cosets
public import Isomorphism.SingleExponential.Subset.Stepper

@[expose] public section

/-!
# The target loop, using the complementary row and column on each branch
-/

noncomputable section

namespace GI.RAM.SingleExponential.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula First First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
open GI.RAM.ShortRead GI.Position.Batches

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Mode}

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (chart (a i))}

theorem Available.pull (h : Available Γ a c) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Available Δ (a ∘ e) (fun i => c (e i)) :=
  Read.pull h e r he

theorem Available.reindex (h : Available Γ a c) (e : β → α) :
    Available (Γ.reindex e) (a ∘ e) (fun i => c (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem Available.get (h : Available Γ a c) (u : Shown Γ (chart ∘ a) I)
    (v : Shown Γ (chart ∘ a) J) :
    Returned Γ a (fun i => c i (I i) (J i)) :=
  h (Δ := Γ) id id (fun _ _ => rfl) I J u v

namespace Input

variable (h : Input Γ a) (old : Available Γ a r)
    (u : Shown Γ (chart ∘ a) I) (v : Shown Γ (chart ∘ a) J)

include h old u v

theorem halves {Q : ∀ i, Axis (chart (a i))} (w : Shown Γ (chart ∘ a) Q)
    (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => splitAnswer (a i) (r i) (I i) (J i) (Q i)) := by
  have p := Mask.half u large
  have left := old.get p w
  have right := old.get (Mask.diff u p) (Mask.diff v w)
  exact h.intersect left right

omit h old u v in
theorem carry {n : α → ℕ} (w : Shown Γ (chart ∘ a) I) :
    Shown (Γ.bindFin n) (chart ∘ (a ∘ Sigma.fst)) (fun z => I z.1) :=
  w.liftFin n

omit h old u v in
theorem entries (rows : ∀ i, List (Axis (chart (a i)))) (choices : Roster Γ (chart ∘ a) rows) :
    Shown (Γ.bindFin (fun i => (rows i).length)) (chart ∘ (a ∘ Sigma.fst))
      (fun z => (rows z.1).get z.2) :=
  GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive.Visible.entries choices

theorem merged (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (chart (a i)))) (choices : Roster Γ (chart ∘ a) rows) :
    Returned (Γ.bindFin (fun i => (rows i).length)) (a ∘ Sigma.fst)
      (fun z => splitAnswer ((a ∘ Sigma.fst) z) (r z.1) (I z.1) (J z.1) ((rows z.1).get z.2)) := by
  have k := h.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  have next := old.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  exact @halves (Σ i, Fin (rows i).length) (Γ.bindFin (fun i => (rows i).length))
    (a ∘ Sigma.fst) (fun z => r z.1) (fun z => I z.1) (fun z => J z.1) k next
    (carry (n := fun i => (rows i).length) u) (carry (n := fun i => (rows i).length) v)
    (fun z => (rows z.1).get z.2) (entries rows choices) (fun z => large z.1)

theorem mergeRows (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (chart (a i)))) (choices : Roster Γ (chart ∘ a) rows) :
    Returned Γ a (fun i => GeneratorCoset.merge
      ((rows i).map (splitAnswer (a i) (r i) (I i) (J i)))) := by
  exact h.collect (X := fun i => Axis (chart (a i))) rows
    (fun i => splitAnswer (a i) (r i) (I i) (J i)) (GI.RAM.First.Quartic.Inflation.Affine.Mixed.Archive.Visible.count choices)
    (h.merged old u v large rows choices)

theorem divided (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => alternatives (a i) (r i) (I i) (J i)) :=
  h.mergeRows old u v large (fun i => targets (a i) (I i) (J i))
    (Mask.targets v h.power (GI.RAM.First.Affine.Chart.Locate.Branch.half (Shown.card u)))

end Input

end GI.RAM.SingleExponential.Subset

