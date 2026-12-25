module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.Retain

@[expose] public section

/-!
# Replay of an ordinary batch on retained letters

The archive uses the original index of each subgroup request. A branch
can be read after extending the context with its parent and coset indices.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Direct

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate
open GI.Auxiliary.SingleExponential.Forest
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Adaptive First.Quartic.Inflation.Affine.Mixed

section

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    {M : α → ℕ} {c : ℕ} {s : ∀ i, Direct (q i) (M i) c}

structure Inputs (Γ : Context α) {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    (s : ∀ i, Direct (q i) (M i) c) : Prop where
  count : Num Γ (fun i => (s i).n)
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Double.Read Δ (fun i => (s (e i)).job (j i))

structure Returned (Γ : Context α) {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
    (s : ∀ i, Direct (q i) (M i) c) (r : ∀ i, (s i).Replies) : Prop where
  get : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (s (e i)).n, Num Δ (fun i => (j i).val) →
      Word Δ (fun i => Solvable.reply ((q (e i)).u.comp ((s (e i)).N (j i)).subtype)
        ((r (e i)) (j i)).answer)

theorem Inputs.weaken (u : Inputs Γ s) {e : β → α} (f : Inclusion Γ Δ e) :
    Inputs Δ (fun i => s (e i)) where
  count := u.count.weaken f
  get g := u.get (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

theorem Returned.weaken {r : ∀ i, (s i).Replies} (u : Returned Γ s r)
    {e : β → α} (f : Inclusion Γ Δ e) :
    Returned Δ (fun i => s (e i)) (fun i => r (e i)) where
  get g := u.get (e := e ∘ _) ⟨g.port ∘ f.port,fun j i =>
    (g.value (f.port j) i).trans (f.value j _)⟩

end

variable {α : Type} {Γ : Context α} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {c : ℕ} {f : entries.Steps c} (a : ∀ i, Part (w i))
    (s : ∀ i, Direct (a i).q (w i).j.dimension c)
    (finish : ∀ i, (s i).Replies → Nonfull (a i).q.goal)
    (v : Site.Input f Γ w d) (h : Inputs Γ s)

include v h in
theorem send (j : ∀ i, Fin (s i).n) (hj : Num Γ (fun i => (j i).val)) :
    Adaptive.Visible (entries.encoding f) Γ (fun i => ((s i).issue (a i) (j i)).val) :=
  entries.arrive f (fun i => (s i).job (j i)) (fun i => (s i).frame (a i) (j i))
    (h.get (e := id) ⟨id,fun _ _ => rfl⟩ j hj) v.frame.degree v.frame.budget v.frame.forest
    (fun i => (s i).listed (a i) (j i)) (fun _ => rfl)

theorem archive (log : BatchRAM.Replies (entries.contract f) Γ (x := fun i => (w i).parent)
    (fun i => (s i).batch (a i) (finish i))) :
    Returned Γ s (fun i => (s i).returned (a i) f) := by
  constructor
  intro β Δ e k j hj
  have r : BatchRAM.Replies (entries.contract f) Δ (x := fun i => (w (e i)).parent)
      (fun i => (s (e i)).batch (a (e i)) (finish (e i))) := log.pull e k.port k.value
  exact BatchRAM.get r j hj

include v h in
theorem handles
    (back : ∀ {β : Type} (e : β → α) (r : ∀ i, (s (e i)).Replies),
      Returned (Γ.reindex e) (fun i => s (e i)) r →
      Word (Γ.reindex e) (fun i => Solvable.reply (a (e i)).q.u (finish (e i) (r i)).answer)) :
    Site.Handles f Γ w (fun i => (s i).task (a i) (finish i)) := by
  refine HandlesInstruction.batch (entries.encoding f) (x := fun i => (w i).parent)
    (fun i => (s i).batch (a i) (finish i)) h.count ?_ ?_
  · intro β e j hj
    exact (send (fun i => a (e i)) (fun i => s (e i)) (v.reindex e)
      (h.weaken ⟨id,fun _ _ => rfl⟩) j hj).compare
  intro β e log
  let r := fun i => (s (e i)).returned (a (e i)) f
  have res := back e r (archive (fun i => a (e i)) (fun i => s (e i))
    (fun i => finish (e i)) log)
  have z := Return.restore (p := fun i => (w (e i)).j.charged) (fun i => (w (e i)).x)
    (fun i => (finish (e i) (r i)).weaken (a (e i)).keeps)
    (v.frame.degree.reindex e) (v.frame.coset.reindex e) res
  exact z.congr fun i => (Relay.verdict_eq (w (e i)).parent
    ((s (e i)).back (a (e i)) (finish (e i)) (r i))).symm

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows.Direct
