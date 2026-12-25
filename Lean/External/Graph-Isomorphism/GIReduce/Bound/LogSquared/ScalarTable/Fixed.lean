module

public import GIReduce.Bound.LogSquared.ScalarTable.Match

@[expose] public section

/-!
# One fixed degree for the compact presentation and the row action

Enlarge the parameter only for this intersection. The degree of the
original cover is still a polynomial factor, outside the string fee.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ScalarTable
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Homogeneous.Terminal GI.Faithful
variable {p d r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (A : Central.Pack N.initial Chief.tablePower r)

open GI.LogSquaredBudget (domain domain_two)
variable {s : ℕ} (C : N.Chief) (h : N.Envelope k s)

def cap (k l : ℕ) := k*2 + (k*6 + ShortClass.degreePower + 1) + k*l

include C h in
theorem packed_size (l : ℕ) : A.val.size ≤ Listed.limit d s (cap k l) := by
  let T : Central.Compact N r := ⟨⟨Frame.Restriction.refl N C.simple C.positive,A.val⟩,A.property⟩
  have he := Central.packed T h
  have ht := domain_two d s
  exact he.trans (Nat.pow_le_pow_right (by omega) (by unfold cap; omega))

omit [DecidableEq P] in
include h in
theorem weight : N.action.weight ≤ domain d s ^ k := by
  have ht : N.action.weight ≤ N.dimension := by rw [N.dimension_eq]; exact N.action.weight_le
  exact ht.trans ((N.dimension_le h.card).trans (Nat.pow_le_pow_left (Chief.log_domain _ _) k))

omit [DecidableEq P] in
include h in
theorem rows {j l : ℕ} (hl : j ≤ N.action.weight ^ l) :
    j ≤ Listed.limit d s (cap k l) := by
  have he := hl.trans (Nat.pow_le_pow_left (weight h) l)
  rw [← pow_mul] at he
  have ht := domain_two d s
  exact he.trans (Nat.pow_le_pow_right (by omega) (by unfold cap; omega))

variable (B : Cyclic.Block) (t : Tables.Input N.G) {l : ℕ} (hl : t.rows ≤ N.action.weight ^ l)

def internal : Tables.Answer N.G × ℕ :=
  matchTable (hint A C.simple C.positive (Listed.degree_limit _ _ _) (packed_size A C h l))
    (forget A) (lift_eq A) B t (rows h hl)

theorem internal_good (hv : Visible (joint A) t) :
    t.Good (Fintype.card P) (internal A C h B t hl).1 :=
  match_good _ _ _ _ _ hv

theorem internal_cost : (internal A C h B t hl).2 ≤
    LogSquaredBudget (feeA (cap k l) B.fee) (feeB (cap k l) B.fee) s d :=
  match_cost _ _ _ _ _ (le_refl _) (packed_size A C h l) h.degree

end GI.LogSquared.ScalarTable
