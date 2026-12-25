module

public import GIMachine.Auxiliary.SingleExponential.Components.Addresses
public import GITheory.Auxiliary.SingleExponential.Components.Individual

@[expose] public section

/-!
# Selecting the first failed address

The complete comparison ranges over all pairs of primitive central
idempotents. The ordering used by the program is the product of the
two splitter orders, including when the address set is empty.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

abbrev good (z : q.Address) := Good q.P q.R q.x.val q.y.val q.gens z
abbrev individual := Individual q.P q.R q.x.val q.y.val
abbrev rejects (j : q.Slot) := ¬q.good (q.atSlot j)

theorem individual_iff : q.individual ↔ ∀ j, q.good (q.atSlot j) := by
  rw [individual,Individual.criterion _ _ _ _ q.gens q.top]
  exact ⟨fun h j => h _,fun h z => q.atSlot_book z ▸ h (q.book z)⟩

open scoped Classical

def failures := Finset.univ.filter q.rejects

theorem mem_failures (j : q.Slot) : j ∈ q.failures ↔ q.rejects j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

variable (h : ¬q.individual)

include h in
theorem has_failure : q.failures.Nonempty := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt q.individual_iff.mpr h)
  exact ⟨j,(q.mem_failures _).mpr hj⟩

def index := q.failures.min' (q.has_failure h)
def bad := q.atSlot (q.index h)

theorem rejects_index : q.rejects (q.index h) :=
  (q.mem_failures _).mp (Finset.min'_mem _ _)

theorem before (j : q.Slot) (hj : j.val < (q.index h).val) : ¬q.rejects j :=
  fun he => (not_le_of_gt (show j < q.index h from hj))
    (Finset.min'_le _ j ((q.mem_failures _).mpr he))

theorem failed [DecidableEq W] : q.Failed (q.ordered (q.bad h)) := by
  intro he
  exact q.rejects_index h (Orbit.good q.P q.R q.x.val q.y.val _ q.gens q.top he _ (q.seed _))

end Comparison
end GI.RAM.Auxiliary.SingleExponential.Components
