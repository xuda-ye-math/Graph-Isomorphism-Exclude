module

public import Isomorphism.SingleExponential.Auxiliary.Components.Endpoints
public import Isomorphism.SingleExponential.Auxiliary.Components.Calibrate

@[expose] public section

/-!
# Locating a proper projection

Use the same product order as for independent comparisons. On a
non-full input this gives a physical seed for the selected orbit.
Testing the first projection there suffices to choose a proper side.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

abbrev both (z : q.Address) := q.leftK z = ⊤ ∧ q.rightK z = ⊤
abbrev full := Endpoints.Full q.P q.R q.x.val
abbrev loses (j : q.Slot) := ¬q.both (q.atSlot j)

theorem full_iff : q.full ↔ ∀ j, q.both (q.atSlot j) :=
  ⟨fun h _ => h _,fun h z => q.atSlot_book z ▸ h (q.book z)⟩

open scoped Classical

def losses := Finset.univ.filter q.loses

theorem mem_losses (j : q.Slot) : j ∈ q.losses ↔ q.loses j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

variable (h : ¬q.full)

include h in
theorem has_loss : q.losses.Nonempty := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt q.full_iff.mpr h)
  exact ⟨j,(q.mem_losses _).mpr hj⟩

def lossIndex := q.losses.min' (q.has_loss h)
def loss := q.atSlot (q.lossIndex h)

theorem loses_at : ¬q.both (q.loss h) :=
  (q.mem_losses _).mp (Finset.min'_mem _ _)

theorem before_loss (j : q.Slot) (hj : j.val < (q.lossIndex h).val) : ¬q.loses j :=
  fun he => (not_le_of_gt (show j < q.lossIndex h from hj))
    (Finset.min'_le _ j ((q.mem_losses _).mpr he))

theorem right_loss (e : q.leftK (q.loss h) = ⊤) : q.rightK (q.loss h) ≠ ⊤ :=
  fun t => q.loses_at h ⟨e,t⟩

theorem loss_ne : cut q.P q.R (q.loss h) q.x.val ≠ 0 :=
  fun e => q.loses_at h (Endpoints.zero _ _ _ _ e)

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, Finite (W i)]

namespace View

variable (h : View Γ q)
include h

theorem endpoints : Num (Γ.bindFin fun i => (q i).total)
    (fun z => bit ((q z.1).both ((q z.1).atSlot z.2))) := by
  let n := fun i => (q i).total
  have t := h.liftFin n
  exact (t.atSlot Sigma.snd (Num.finIndex Γ n)).both t

theorem full : Num Γ (fun i => bit (q i).full) :=
  (allFin (P := fun i j => (q i).both ((q i).atSlot j)) h.total h.endpoints).congr
    fun i => congrArg bit (propext (q i).full_iff.symm)

variable (f : ∀ i, ¬(q i).full)

theorem lossIndex : Num Γ (fun i => ((q i).lossIndex (f i)).val) :=
  firstFin (p := fun i => (q i).loses) h.total (bit_not h.endpoints)
    (fun i => (q i).lossIndex (f i)) (fun i => (q i).loses_at (f i))
    (fun i => (q i).before_loss (f i))

theorem loss : Marked Γ q (fun i => (q i).loss (f i)) :=
  h.atSlot _ (h.lossIndex f)

end View
end GI.RAM.Auxiliary.SingleExponential.Components
