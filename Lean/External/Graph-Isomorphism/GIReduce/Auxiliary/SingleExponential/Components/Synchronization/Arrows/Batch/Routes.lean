module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.BridgeDerived
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Colors

@[expose] public section

/-!
# Field-fixing movements on a displayed deck

The same list of parent pairs is used for every branch number.
Padding a short transversal with identities repeats a genuine movement
and leaves the union of the branch answers unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Auxiliary.SingleExponential.Components.Synchronization
open GI.Position.Batches GI.Position.BudgetTest GI.Tables

variable {s : ℕ} {G : Type} [Group G] (D : Deck G) (u : G →* Equiv.Perm (Fin s))
    (hu : Function.Injective u) (i j : D.Index)

abbrev H := D.action.stabilizer i

abbrev N := (commutator (H D i)).map (H D i).subtype

theorem le : N D i ≤ H D i := by
  rintro _ ⟨h, _, rfl⟩
  exact h.property

theorem atRow_eq : listGroup (D.atRow i) = H D i := by
  ext g
  exact (D.row i g).trans (D.move_iff i i g).symm

def base : List (H D i) := inside (H D i) (D.atRow i) (atRow_eq D i)

theorem base_map : (base D i).map (H D i).subtype = D.atRow i := inside_map _ _ _

theorem top : listGroup (base D i) = ⊤ := inside_top _ _ _

abbrev label := u.comp (H D i).subtype

include hu in
theorem faithful : Function.Injective (label D u i) := hu.comp Subtype.val_injective

section

variable [DecidableEq G]

def raw : List G := (Derived.gens (label D u i) (base D i)).map (H D i).subtype

include hu in
theorem generated : listGroup (raw D u i) = N D i := by
  rw [raw, listGroup_map, Derived.generated _ (faithful D u hu i) _ (top D i)]

def gens : List (N D i) := inside (N D i) (raw D u i) (generated D u hu i)

theorem gens_map : (gens D u hu i).map (N D i).subtype = raw D u i := inside_map _ _ _

theorem gens_top : listGroup (gens D u hu i) = ⊤ := inside_top _ _ _

end

abbrev Slot (s : ℕ) := Fin (2 ^ (2 * s))

abbrev through := (D.rep i)⁻¹ * D.rep j

theorem through_moves : D.action.act i (through D i j) = j := by
  rw [D.move_iff, through, mul_inv_cancel_left, mul_inv_cancel]
  exact D.J.one_mem

abbrev reps (s : ℕ) := Derived.reps s (base D i)

def pick (z : Slot s) : H D i :=
  if h : z.val < (reps D i s).length then (reps D i s).get ⟨z.val, h⟩ else 1

def offset (z : Slot s) : G := (pick D i z).val * through D i j

theorem moves (z : Slot s) : D.action.act i (offset D i j z) = j := by
  have h : D.action.act i (pick D i z).val = i := (pick D i z).property
  rw [offset, D.action.act_mul, h, through_moves]

theorem acts (z : Slot s) (k : N D i) :
    D.action.act i (k.val * offset D i j z) = j := by
  have h : D.action.act i k.val = i := le D i k.property
  rw [D.action.act_mul, h, moves]

variable [Finite G]

include hu in
theorem covers {g : G} (hg : D.action.act i g = j) :
    ∃ z : Slot s, ∃ k : N D i, k.val * offset D i j z = g := by
  let t := through D i j
  have h : g * t⁻¹ ∈ H D i := by
    change D.action.act i (g * t⁻¹) = i
    rw [D.action.act_mul, hg, ← through_moves D i j, ← D.action.act_mul, mul_inv_cancel,
      D.action.act_one]
  let b : H D i := ⟨g * t⁻¹,h⟩
  obtain ⟨r, hr, e⟩ := Derived.covers (label D u i) (faithful D u hu i) (base D i) (top D i) b
  obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hr
  have hm := Derived.length_le (label D u i) (faithful D u hu i) (base D i) (top D i)
  let z : Slot s := ⟨m.val, m.isLt.trans_le hm⟩
  have hz : pick D i z = (reps D i s).get m := dite_eq_left m.isLt
  have hm' : b * (pick D i z)⁻¹ ∈ commutator (H D i) := by rw [hz]; exact e
  refine ⟨z,⟨_,⟨_, hm', rfl⟩⟩,?_⟩
  change g * t⁻¹ * (pick D i z).val⁻¹ * ((pick D i z).val * t) = g
  rw [mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Routes
