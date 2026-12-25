module

public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.PencilMotion
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Evaluation
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.ScalarAction
public import Isomorphism.SingleExponential.Auxiliary.Components.Synchronization.Arrows.Batch.RuleInput

@[expose] public section

/-!
# Displaying the field-linear rule

The same ordered rule is used for the two kinds of requests. Changing
the offset or switching from a source to a target comparison changes
only the list of conjugating units in the right pencil.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
open GI.Auxiliary.SingleExponential.Components.Synchronization.SmallRoot
open GI.Position.Batches GI.FiniteAlgebra Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic
open Double First.Quartic.Inflation BasisRAM Ideals Aggregate
open scoped GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Fiber

namespace Pencil

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ} [∀ i, Fact (p i).Prime]
    {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)] [∀ i, Finite (W i)]
    {q : ∀ i, Comparison (p i) (G i) (X i) (W i)} {d : Hand}
    {A : ∀ i, (q i).DemandAt d}
    {c : ∀ i, (vertex (q i).P (q i).R d).Center}
    {N : ∀ i, Subgroup (G i)} {k : α → ℕ} {T : ∀ i, Fiber (A i) (c i) (N i) (k i)}
    {B : ∀ i, Pencils (A i) (Fintype.card (X i))}

private theorem castWord {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    (q : Comparison p G X W) (d : Hand) {i j : (q.side d).Center}
    (e : i = j) (x : (Corner i)ˣ) :
    vector (q.localBasis d i).2 x.val =
      vector (q.localBasis d j).2 (eqUnit (F := ZMod p) e x).val := by
  subst j
  rfl

namespace Display

variable (u : Display Γ q d A B) (f : FiberRead Γ q d A c N k T)
    (hk : ∀ i, 0 < k i) (l : ∀ i, List (N i))
    (fix : ∀ i, N i ≤ fieldStab (vertex (q i).P (q i).R d).motion (c i))
    (hl : ∀ i, listGroup (l i) = ⊤)
    (hg : PermList Γ (fun i => (l i).map ((q i).u.comp (N i).subtype)))
    (τ : ∀ i, G i) (ht : Scan.Table Γ (fun i => (q i).u (τ i)))
include u f

include ht in
theorem targets : Layout.UnitsRead Γ (Here q A T B) (fun i => (T i).targets (τ i)) := by
  let z := fun i : Σ j, Fin (k j) => (T i.1).z i.2
  have hz := f.row (e := Sigma.fst) (Δ := Γ.bindFin k) ⟨some, fun _ _ => rfl⟩
    Sigma.snd (Num.finIndex Γ k)
  exact (u.source.liftFin k).offset z hz (fun i => c i.1)
    (fun i => (T i.1).center i.2) (fun i => τ i.1) (Word.liftFin ht k)

include ht in
theorem sources : Layout.UnitsRead Γ (Here q A T B) (fun i => (T i).sources (τ i)) := by
  let z := fun i : Σ j, Fin (k j) => (T i.1).z i.2
  have hz := f.row (e := Sigma.fst) (Δ := Γ.bindFin k) ⟨some, fun _ _ => rfl⟩
    Sigma.snd (Num.finIndex Γ k)
  have h := (u.source.liftFin k).source z hz (fun i => τ i.1) (Word.liftFin ht k)
  unfold Layout.UnitsRead
  refine h.congr fun i => ?_
  change _ = vector ((q i.1).localBasis d (c i.1)).2
    (eqUnit (F := ZMod (p i.1)) ((T i.1).center i.2)
      ((A i.1).rules.U (z i) (τ i.1))).val
  exact castWord (q i.1) d ((T i.1).center i.2) _

variable [∀ i, DecidableEq (G i)]
include hg hk

private theorem actions (V : ∀ i, Fin (k i) → (Corner (c i))ˣ) :
    Word Γ (fun i =>
      let a := input (q i) (A i) (T i) (l i) (fix i) (hl i) (B i) (V i)
      matrix (rowEndBasis a.b) (a.l.map a.action)) :=
  u.turnList f hk fix l hg

theorem send (V : ∀ i, Fin (k i) → (Corner (c i))ˣ)
    (hv : Layout.UnitsRead Γ (Here q A T B) V) :
    RuleJob.Visible Γ (fun i => input (q i) (A i) (T i) (l i) (fix i) (hl i) (B i) (V i)) := by
  have h := u.coordinates f hk
  exact ⟨h.field, h.ambient, h.space, h.fieldMap, h.scalarMap,
    ⟨h.space, h.fieldMap.target, h.columns (fun _ => 1) h.ones⟩,
    ⟨h.space, h.fieldMap.target, h.columns V hv⟩,
    h.point, u.source.known.degree, hg, u.actions f hk l fix hl hg V⟩

include ht in
theorem target :
    RuleJob.Visible Γ (fun i => input (q i) (A i) (T i) (l i) (fix i) (hl i) (B i)
      ((T i).targets (τ i))) :=
  u.send f hk l fix hl hg _ (u.targets f τ ht)

include ht in
theorem initial :
    RuleJob.Visible Γ (fun i => input (q i) (A i) (T i) (l i) (fix i) (hl i) (B i)
      ((T i).sources (τ i))) :=
  u.send f hk l fix hl hg _ (u.sources f τ ht)

end Display

end Pencil

end GI.RAM.Auxiliary.SingleExponential.Components.Arrows
