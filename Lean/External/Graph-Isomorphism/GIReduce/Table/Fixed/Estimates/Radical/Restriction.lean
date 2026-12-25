module

public import GIReduce.Table.Fixed.Estimates.Radical.Combine

@[expose] public section

/-!
# Restricted labels for arbitrary actions of the radical quotient

For each row the stabilizer preserves the chosen marks and contains
their pointwise stabilizer. No transitivity is required. The same
constructed marking serves for both local order bounds.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple GI.Tables.Label

variable {d k n a : ℕ} {x : ImageTask d k}

namespace Combine

variable {B : Node x} (hd : 5 ≤ d) (τ : RightAction x.P (Fin n))
    (hb : B.group ≤ τ.toPerm.ker) (i : Fin n) (l : List (Column B a))

theorem degree : (marks hd τ hb i l).n ≤
    (l.map Column.count).sum * ((Scales.mk d).P ^ sparseExponent a 0 + 2) + 1 := by
  induction l with
  | nil => simp [marks,Marking.singleton]
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_mul,Nat.add_assoc]
    exact Nat.add_le_add (c.correct τ hb i hd).degree ih

theorem clusters : (marks hd τ hb i l).m ≤ 2 * (l.map Column.count).sum + 1 := by
  induction l with
  | nil => simp [marks,Marking.singleton]
  | cons c l ih =>
    rw [List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_assoc]
    exact Nat.add_le_add (c.correct τ hb i hd).clusters ih

end Combine

def localWidth (n t : ℕ) := max t (20 * (1 + Nat.clog 2 n))

namespace Done

variable (z : Done x a) (hd : 5 ≤ d) (τ : RightAction x.P (Fin n))
    (hb : z.base.group ≤ τ.toPerm.ker) (i : Fin n)

def marking := Combine.marks hd τ hb i z.columns

theorem detect : (z.marking hd τ hb i).fixed ≤ τ.stabilizer i := by
  intro g hg
  obtain ⟨w,hw,hm,_⟩ := Combine.correct hd τ hb i z.columns g z.commute hg
  have h := z.finished ((z.exact _).mpr hm)
  have ht : w⁻¹ * g ∈ τ.stabilizer i := (τ.ker_iff_fixed _).mp (hb h) i
  simpa using (τ.stabilizer i).mul_mem hw ht

def restriction {t : ℕ} (cap : LocalCap d a t) :
    Restriction τ i (z.marking hd τ hb i).layer (z.marking hd τ hb i).active d (localWidth n t) where
  mode := .mixed (Combine.mixed hd τ hb i _ (cap.mono (le_max_left _ _)) (le_max_right _ _))
  positive := Combine.positive hd τ hb i _
  stable := Combine.stable hd τ hb i _
  detect := z.detect hd τ hb i

variable (F : First x) (hf : IsMulCommutative F.U)

include hf in
theorem degree : (z.marking hd τ hb i).n ≤
    13 * Nat.clog 2 x.b * ((Scales.mk d).P ^ sparseExponent a 0 + 2) + 1 :=
  (Combine.degree hd τ hb i z.columns).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (z.toState.width F hf)) _)

include hf in
theorem clusters : (z.marking hd τ hb i).m ≤ 26 * Nat.clog 2 x.b + 1 := by
  have h := z.toState.width F hf
  exact (Combine.clusters hd τ hb i z.columns).trans (by omega)

end Done

end GI.Tables.Fixed.Radical
