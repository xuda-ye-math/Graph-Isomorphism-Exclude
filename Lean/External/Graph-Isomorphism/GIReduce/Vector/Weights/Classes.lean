module

public import GIReduce.Vector.Selection.Translations
public import GITheory.Vector.Weights.Payment

@[expose] public section

/-!
# Local bit lengths and their invariant classes

The integer widths are input per color. For example, compute them
from the listed local group orders, using width one for a trivial
group. Every descendant uses exactly the same widths on surviving
positions. An empty domain uses the default value one.
-/

namespace GI.Position.Batches.Mixed.Node

open GI.Tables GI.Selection

universe u v w
variable {G P : Type} {ι : Type v} {F : Type w} {t : ℕ} [Group G] [DecidableEq ι]
  [Field F] (N : Node.{u} G ι P F t)

variable (e : ι → ℕ)

def width (x : N.X) := e (N.A.color x)

structure Widths : Prop where
  positive : ∀ x, 0 < N.width e x
  bounded : ∀ x, N.width e x ≤ t
  order : ∀ x, Nat.card (N.A.locals (N.A.color x)) ≤ 2^N.width e x

noncomputable def localWidths (i : ι) := max 1 (Nat.clog 2 (Nat.card (N.A.locals i)))

theorem localWidths_valid (ht : 0 < t) : N.Widths N.localWidths where
  positive _ := le_max_left 1 _
  bounded x := max_le ht (Nat.clog_le_of_le_pow (N.R.sizes x))
  order x := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

def focus := (N.R.positions.map (N.width e)).headD 1

theorem focused (hn : 0 < N.degree) : (same (N.width e) (N.focus e)).Nonempty := by
  have h : 0 < N.R.positions.length := hn.trans_eq N.position_length.symm
  unfold focus
  cases he : N.R.positions with
  | nil => rw [he] at h; contradiction
  | cons x l => exact ⟨x,(same_iff _ _).mpr rfl⟩

theorem focus_bounds (ht : 0 < t) (h : N.Widths e) : 0 < N.focus e ∧ N.focus e ≤ t := by
  unfold focus
  cases N.R.positions with
  | nil => exact ⟨Nat.zero_lt_one,ht⟩
  | cons x l => exact ⟨h.positive x,h.bounded x⟩

theorem same_stable (a : ℕ) : Selection.Stable N.positions ⊤ (same (N.width e) a) := by
  intro l _
  ext x
  change x ∈ (subsets N.A.action).act _ (N.η l) ↔ _
  rw [subsets_mem,same_iff,same_iff]
  change e (N.A.color ((N.η l).val.outer x)) = a ↔ e (N.A.color x) = a
  rw [N.A.color_eq]

variable [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]

theorem widths_child (hw : N.Widths e) (p : N.Rows) (i : p.Index) (q : N.Vector p i)
    (h : N.Valid p i q) (a : N.Coefficients p i q) : (N.child p i q h a).Widths e where
  positive x := hw.positive x.val
  bounded x := hw.bounded x.val
  order x := hw.order x.val

end GI.Position.Batches.Mixed.Node
