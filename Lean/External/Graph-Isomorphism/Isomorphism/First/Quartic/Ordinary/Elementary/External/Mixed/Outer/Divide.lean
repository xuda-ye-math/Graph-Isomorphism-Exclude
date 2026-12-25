module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Cosets
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Stepper

@[expose] public section

/-!
# The target loop, using the complementary row and column on each branch
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.ShortRead GI.Position.Batches
open Mixed.Local (Task)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (board (a i))}

theorem Available.pull (h : Available Γ a c) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Available Δ (a ∘ e) (fun i => c (e i)) :=
  Read.pull h e r he

theorem Available.reindex (h : Available Γ a c) (e : β → α) :
    Available (Γ.reindex e) (a ∘ e) (fun i => c (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem Available.get (h : Available Γ a c) (u : Shown Γ (board ∘ a) I)
    (v : Shown Γ (board ∘ a) J) :
    Returned Γ a (fun i => c i (I i) (J i)) :=
  h (Δ := Γ) id id (fun _ _ => rfl) I J u v

namespace Input

variable (h : Input Γ a) (old : Available Γ a r)
    (u : Shown Γ (board ∘ a) I) (v : Shown Γ (board ∘ a) J)

include h old u v

theorem halves {Q : ∀ i, Axis (board (a i))} (w : Shown Γ (board ∘ a) Q)
    (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => answer (a i) (r i) (I i) (J i) (Q i)) := by
  have p := Mask.half u large
  have left := old.get p w
  have right := old.get (Mask.diff u p) (Mask.diff v w)
  exact h.intersect left right

omit h old u v in
theorem carry {n : α → ℕ} (w : Shown Γ (board ∘ a) I) :
    Shown (Γ.bindFin n) (board ∘ (a ∘ Sigma.fst)) (fun z => I z.1) :=
  w.liftFin n

omit h old u v in
theorem entries (rows : ∀ i, List (Axis (board (a i)))) (choices : Roster Γ (board ∘ a) rows) :
    Shown (Γ.bindFin (fun i => (rows i).length)) (board ∘ (a ∘ Sigma.fst))
      (fun z => (rows z.1).get z.2) :=
  Archive.Visible.entries choices

theorem merged (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (board (a i)))) (choices : Roster Γ (board ∘ a) rows) :
    Returned (Γ.bindFin (fun i => (rows i).length)) (a ∘ Sigma.fst)
      (fun z => answer ((a ∘ Sigma.fst) z) (r z.1) (I z.1) (J z.1) ((rows z.1).get z.2)) := by
  have k := h.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  have next := old.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  exact @halves (Σ i, Fin (rows i).length) (Γ.bindFin (fun i => (rows i).length))
    (a ∘ Sigma.fst) (fun z => r z.1) (fun z => I z.1) (fun z => J z.1) k next
    (carry (n := fun i => (rows i).length) u) (carry (n := fun i => (rows i).length) v)
    (fun z => (rows z.1).get z.2) (entries rows choices) (fun z => large z.1)

theorem mergeRows (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (board (a i)))) (choices : Roster Γ (board ∘ a) rows) :
    Returned Γ a (fun i => GeneratorCoset.merge
      ((rows i).map (answer (a i) (r i) (I i) (J i)))) := by
  exact h.collect (X := fun i => Axis (board (a i))) rows
    (fun i => answer (a i) (r i) (I i) (J i)) (Archive.Visible.count choices)
    (h.merged old u v large rows choices)

theorem divided (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => alternatives (a i) (r i) (I i) (J i)) :=
  h.mergeRows old u v large (fun i => targets (a i) (I i) (J i))
    (Mask.targets v h.masks.power (GI.RAM.First.Affine.Chart.Locate.Branch.half (Shown.card u)))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

