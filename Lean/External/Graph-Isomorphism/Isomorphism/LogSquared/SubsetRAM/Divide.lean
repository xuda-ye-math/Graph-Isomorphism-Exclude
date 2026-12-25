module

public import Isomorphism.LogSquared.SubsetRAM.Cosets
public import Isomorphism.LogSquared.SubsetRAM.Stepper

@[expose] public section

/-!
# The target loop, using the complementary row and column on each branch
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset
open Formula Image Mixed.Cover GI.RAM.ShortRead GI.Position.Batches
open Mixed.Outer (Axis Data Read Full loop pass replay)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {a : α → Task}

variable {c r : ∀ i, Matrix (a i)} {I J : ∀ i, Axis (deck (a i))}

theorem Available.pull (h : Available Γ a c) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j i, Δ.val (r j) i = Γ.val j (e i)) :
    Available Δ (a ∘ e) (fun i => c (e i)) :=
  Read.pull h e r he

theorem Available.reindex (h : Available Γ a c) (e : β → α) :
    Available (Γ.reindex e) (a ∘ e) (fun i => c (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem Available.get (h : Available Γ a c) (u : Shown Γ (deck ∘ a) I)
    (v : Shown Γ (deck ∘ a) J) :
    Returned Γ a (fun i => c i (I i) (J i)) :=
  h (Δ := Γ) id id (fun _ _ => rfl) I J u v

namespace Input

variable (h : Input Γ a) (old : Available Γ a r)
    (u : Shown Γ (deck ∘ a) I) (v : Shown Γ (deck ∘ a) J)

include h old u v

theorem halves {Q : ∀ i, Axis (deck (a i))} (w : Shown Γ (deck ∘ a) Q)
    (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => answer (a i) (r i) (I i) (J i) (Q i)) := by
  have p := Outer.Mask.half u large
  have left := old.get p w
  have right := old.get (Outer.Mask.diff u p) (Outer.Mask.diff v w)
  exact h.intersect left right

omit h old u v in
theorem carry {n : α → ℕ} (w : Shown Γ (deck ∘ a) I) :
    Shown (Γ.bindFin n) (deck ∘ (a ∘ Sigma.fst)) (fun z => I z.1) :=
  w.liftFin n

omit h old u v in
theorem entries (rows : ∀ i, List (Axis (deck (a i)))) (choices : Roster Γ (deck ∘ a) rows) :
    Shown (Γ.bindFin (fun i => (rows i).length)) (deck ∘ (a ∘ Sigma.fst))
      (fun z => (rows z.1).get z.2) :=
  Archive.Visible.entries choices

theorem merged (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (deck (a i)))) (choices : Roster Γ (deck ∘ a) rows) :
    Returned (Γ.bindFin (fun i => (rows i).length)) (a ∘ Sigma.fst)
      (fun z => answer ((a ∘ Sigma.fst) z) (r z.1) (I z.1) (J z.1) ((rows z.1).get z.2)) := by
  have k := h.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  have next := old.pull (Δ := Γ.bindFin (fun i => (rows i).length)) Sigma.fst some (fun _ _ => rfl)
  exact @halves (Σ i, Fin (rows i).length) (Γ.bindFin (fun i => (rows i).length))
    (a ∘ Sigma.fst) (fun z => r z.1) (fun z => I z.1) (fun z => J z.1) k next
    (carry (n := fun i => (rows i).length) u) (carry (n := fun i => (rows i).length) v)
    (fun z => (rows z.1).get z.2) (entries rows choices) (fun z => large z.1)

theorem mergeRows (large : ∀ i, 2 ≤ (I i).card)
    (rows : ∀ i, List (Axis (deck (a i)))) (choices : Roster Γ (deck ∘ a) rows) :
    Returned Γ a (fun i => GeneratorCoset.merge
      ((rows i).map (answer (a i) (r i) (I i) (J i)))) := by
  exact h.collect (X := fun i => Axis (deck (a i))) rows
    (fun i => answer (a i) (r i) (I i) (J i)) (Archive.Visible.count choices)
    (h.merged old u v large rows choices)

theorem divided (large : ∀ i, 2 ≤ (I i).card) :
    Returned Γ a (fun i => alternatives (a i) (r i) (I i) (J i)) :=
  h.mergeRows old u v large (fun i => targets (a i) (I i) (J i))
    (Outer.Mask.targets v h.power (GI.RAM.First.Affine.Chart.Locate.Branch.half (Shown.card u)))

end Input

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SubsetPlay
