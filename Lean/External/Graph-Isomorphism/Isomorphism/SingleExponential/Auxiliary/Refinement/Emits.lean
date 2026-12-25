module

public import Isomorphism.SingleExponential.Auxiliary.Refinement.Loaded

@[expose] public section

/-!
# Reading a single step

A step that finishes leaves the record unchanged. The exit is read
only after the last step, at which point termination supplies the
equality required by the second field.
-/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Layers GI.Auxiliary.SingleExponential.Forest
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.Common.Regular
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
attribute [local instance] GI.Auxiliary.Projection.Common.finite
open GI.Auxiliary.SingleExponential.Model GI.Auxiliary.Residue GI.Auxiliary.Radical
open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection Module MulOpposite
open GI.Auxiliary.SingleExponential.Refinement

namespace Reduction

open RefinementRAM

structure Emits {α : Type} {c : ℕ} (f : Components.entries.Steps c) (Γ : Context α)
    (w : α → Site) (t : ∀ i, (w i).Prepared) (r : ∀ i, (t i).Ready) {P : α → Prop}
    (a : ∀ i, Arena (t i) (r i) (P i)) (s : ∀ i, (a i).States)
    (m : ∀ i, (a i).Step (s i) c) : Prop where
  step : Word Γ (fun i => RefinementRAM.packet (w i).x.localList (m i).advance)
  final : ∀ z : ∀ i, Trial ((t i).Decision (r i) c) (P i),
    (∀ i, m i = .finish (z i)) → Report f Γ w t r z

variable {α β : Type} {Γ : Context α} {Δ : Context β} {c : ℕ}
    {f : Components.entries.Steps c} {w : α → Site} {d : ∀ i, Displayed (w i).x}
    {t : ∀ i, (w i).Prepared} {r : ∀ i, (t i).Ready}
    {P : α → Prop} {a : ∀ i, Arena (t i) (r i) (P i)}
    {s : ∀ i, (a i).States}
    {m n : ∀ i, (a i).Step (s i) c}

namespace Emits

theorem congr (h : Emits f Γ w t r a s m) (e : ∀ i, m i = n i) :
    Emits f Γ w t r a s n := (funext e : m = n) ▸ h

theorem branch (p : α → Prop) (hp : Num Γ (fun i => bit (p i)))
    (yes : Emits f (Γ.reindex (@Subtype.val α p)) (fun i => w i.val)
      (fun i => t i.val) (fun i => r i.val) (fun i => a i.val) (fun i => s i.val)
      (fun i => m i.val))
    (no : Emits f (Γ.reindex (@Subtype.val α fun i => ¬p i)) (fun i => w i.val)
      (fun i => t i.val) (fun i => r i.val) (fun i => a i.val) (fun i => s i.val)
      (fun i => m i.val)) :
    Emits f Γ w t r a s m where
  step := cases_word hp yes.step no.step
  final z e := Report.branch p hp (yes.final (fun i => z i.val) (fun i => e i.val))
    (no.final (fun i => z i.val) (fun i => e i.val))

theorem finish (h : Loaded Γ w s) (z : ∀ i, Trial ((t i).Decision (r i) c) (P i))
    (eq : ∀ i, m i = .finish (z i)) (run : Report f Γ w t r z) :
    Emits f Γ w t r a s m where
  step := h.pack.congr fun i => by rw [eq]; rfl
  final y e := by
    have he : z = y := funext fun i => Change.finish.inj ((eq i).symm.trans (e i))
    exact he ▸ run

theorem lower (y : ∀ i, (a i).States) (lt : ∀ i, (y i).weight < (s i).weight)
    (eq : ∀ i, m i = .lower (y i) (lt i)) (run : Loaded Γ w y) :
    Emits f Γ w t r a s m where
  step := run.pack.congr fun i => by rw [eq]; rfl
  final _ e := Report.pass fun i => by cases (eq i).symm.trans (e i)

end Emits
end Reduction

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
