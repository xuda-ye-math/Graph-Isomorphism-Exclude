module

public import GIReduce.Vector.Homogeneous.Enumeration.Pack

@[expose] public section

/-!
# The table reduction at a fixed order cutoff

The projected solver uses the visible class parameter for both the
small section test and the search for a natural alternating action.
The graph uses the identity projection. It pays for constructing the
request scale even on executions with no recursive calls.
-/

noncomputable section

namespace GI.SingleExponential.Table

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Bound
open GI.Vector.Homogeneous.Terminal

variable {G : Type} [Group G] {d s : ℕ}

abbrev internal := Row.Enumeration.internalRates (Row.seed 0) Row.Enumeration.familyExponent
abbrev primitive := Row.Enumeration.primitivePower (Row.seed 0) Row.Enumeration.familyExponent
def power := Row.Enumeration.outer internal primitive primitive

def withSetup (r : Rates) (a : ℕ) : Rates where
  localPrice := ⟨⟨a + 2,a + 2⟩,⟨a,a⟩,⟨a,a⟩⟩
  auxiliary := r.auxiliary
  operation := r.operation

abbrev rates := withSetup internal power

theorem identity_visible (t : Tables.Input G) : Visible (MonoidHom.id G) t := by
  constructor
  · simp
  · intro i j b _
    simp

variable (main : GI.CFSG.Factors)

def plan (hd : 5 ≤ d) (R : Numbered d s G) (t : Tables.Input G) : Cmd R internal t (Answer G) :=
  Row.Enumeration.program (Row.Enumeration.service (Row.seed 0) hd main.aut)
    R t hd le_rfl R.classBound (identity_visible t)

def reduction (d : ℕ) (hd : 5 ≤ d) : Reduction rates d where
  expand R t := .charge (Scales.mk d).P (plan main hd R t)

theorem reduction_correct (d : ℕ) (hd : 5 ≤ d) : (reduction main d hd).Correct := by
  intro H _ n R t f h
  exact Row.Enumeration.program_correct
    (Row.Enumeration.service (Row.seed 0) hd main.aut)
    R t hd le_rfl R.classBound (identity_visible t) f h

private theorem setup {p n : ℕ} (hp : 1 ≤ p) (h : 2 ≤ n) (a : ℕ) :
    p + (p * n) ^ a ≤ p ^ (a + 2) * n ^ (a + 2) := by
  have hn := Nat.le_mul_of_pos_left n hp
  have he : 2 ≤ p * n := h.trans hn
  have he' : p ≤ p * n := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : p ≤ (p * n) ^ (a + 1) :=
    he'.trans (Nat.le_self_pow (by omega) _)
  have h₂ : (p*n)^a ≤ (p*n)^(a+1) := Nat.pow_le_pow_right (show 1 ≤ p * n by omega) (Nat.le_succ a)
  rw [← Nat.mul_pow,Nat.pow_succ (p * n) (a+1)]
  exact (show p + (p*n)^a ≤ (p*n)^(a+1)*2 by omega).trans (Nat.mul_le_mul_left _ he)

private theorem priced {r : Rates} {e b : ℕ}
    (M : Row.Enumeration.Service d r e b) (hd : 5 ≤ d) (R : Numbered d s G)
    (t : Tables.Input G) (f : Replies R r t) :
    Query.Within (fun q => q.val.measure R) f
      (.charge (Scales.mk d).P
        (Row.Enumeration.program M R t hd le_rfl R.classBound (identity_visible t)))
      ((withSetup r (Row.Enumeration.outer r e b)).limits (Scales.mk d) (t.measure R)) := by
  let a := Row.Enumeration.outer r e b
  have hc := Row.Enumeration.program_cost M
    R t hd le_rfl R.classBound (identity_visible t) f (Nat.le_add_right _ _)
  have h : Row.Enumeration.amount d a (t.measure R) =
      (Scales.mk d).P ^ a * (t.measure R) ^ a := Nat.mul_pow _ _ _
  exact Charges.raise (Charges.charge _ hc)
    (setup (Scales.mk d).P_pos ((by decide : 2 ≤ 16).trans (t.min_measure R)) a)
    h.le h.le

theorem reduction_priced (d : ℕ) (hd : 5 ≤ d) : (reduction main d hd).Priced := by
  intro H _ n R t f
  exact priced (Row.Enumeration.service (Row.seed 0) hd main.aut) hd R t f

end GI.SingleExponential.Table
