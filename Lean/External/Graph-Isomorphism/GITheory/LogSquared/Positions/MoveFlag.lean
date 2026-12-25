module

public import GITheory.LogSquared.Positions.MoveGenerators
public import GITheory.LogSquared.Positions.MoveDual

@[expose] public section

/-!
# Primal and dual increments along the same flag
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}

def changeAt (U W : Submodule E V) : ℕ := by
  classical
  exact if Silent ρ Y U W then 0 else finrank E W - finrank E U

def front (U : Submodule E V) := finrank E (spanOn ρ Y U)
def back (U : Submodule E V) := finrank E (spanOn (dual ρ) Y U.dualAnnihilator)

variable [FiniteDimensional E V] [Group.IsPerfect Y] {s : List G} (hs : listGroup s = Y)

include hs in
theorem increment (hu : Preserves ρ Y U) (hw : Preserves ρ Y W) (hle : U ≤ W) :
    front ρ Y W + back ρ Y U ≤
      front ρ Y U + back ρ Y W + 2*s.length*changeAt ρ Y U W := by
  unfold front back changeAt
  split
  · rename_i h
    rw [mul_zero,add_zero]
    exact Nat.add_le_add (Submodule.finrank_mono (silent_step ρ Y h))
      (Submodule.finrank_mono (silent_step _ _ (silent_dual ρ Y h)))
  have hf := advance ρ Y hs hw hle
  have hb := advance (dual ρ) Y hs (preserves_dual ρ Y hu)
    (Submodule.dualAnnihilator_anti hle)
  have hd : finrank E U.dualAnnihilator - finrank E W.dualAnnihilator =
      finrank E W - finrank E U := by
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    omega
  rw [hd] at hb
  rw [mul_assoc,two_mul]
  omega

structure Flag (n : ℕ) where
  term : Fin (n+1) → Submodule E V
  first : term 0 = ⊥
  last : term (Fin.last n) = ⊤
  stable : ∀ i, Preserves ρ Y (term i)
  next : ∀ i : Fin n, term i.castSucc ≤ term i.succ

variable {n : ℕ}

def Flag.mass (A : Flag ρ Y n) :=
  ∑ i : Fin n, changeAt ρ Y (A.term i.castSucc) (A.term i.succ)

theorem telescope (f : Fin (n+1) → ℕ) :
    (∑ i : Fin n, f i.succ) + f 0 = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  rw [add_comm,← Fin.sum_univ_succ,Fin.sum_univ_castSucc]

include hs in
theorem flag_bound (A : Flag ρ Y n) :
    amount ρ Y ≤ 2*s.length*A.mass ρ Y := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => increment ρ Y hs (A.stable _) (A.stable _) (A.next i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hf := telescope (n := n) (fun i => front ρ Y (A.term i))
  have hb := telescope (n := n) (fun i => back ρ Y (A.term i))
  have hf0 : front ρ Y (A.term 0) = 0 := by rw [A.first,front,span_bot,finrank_bot]
  have hbn : back ρ Y (A.term (Fin.last n)) = 0 := by
    rw [A.last,back,Submodule.dualAnnihilator_top,span_bot,finrank_bot]
  have he : amount ρ Y = front ρ Y (A.term (Fin.last n)) + back ρ Y (A.term 0) := by
    rw [A.last,A.first,front,back,Submodule.dualAnnihilator_bot,span_top,span_top,amount,covectors]
  rw [he,Flag.mass]
  omega

end Movement

end GI.LogSquared.Positions
end

