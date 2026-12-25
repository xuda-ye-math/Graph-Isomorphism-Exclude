module

public import GIReduce.LogSquared.Coordinates.MatrixCertified
public import GIReduce.LogSquared.Coordinates.Isometries

@[expose] public section

/-! # Both natural covers return the exact matrix search in the recovered order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Models GI.FiniteAlgebra Module
open Matrix GI.ClassicalGroup
open _root_.CFSG.Open GI.Simple.ClassicalBridge
open scoped MatrixGroups

namespace Readout

variable {T E X : Type} [Group T] [Field E] [DecidableEq E]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} (Q : ProjectiveRight E J X)

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra E K]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p n : ℕ} [Fact p.Prime]
    {Q} (hJ : GI.Simple.inner T ≤ J) (hi : Absolute K Q (innerAction hJ))
    (hd : 2 ≤ finrank E X) (hp : (p : K) ≠ 0)
    (D : Inputs Q)
variable [Finite T] [IsSimpleGroup T]


variable [DecidableEq T] {u : List T} (hu : ∀ x, x ∈ u)
    {r : ℕ} (b : Basis (Fin r) E X)

variable (hv : D.vectors = List.ofFn b) (hf : D.forms = List.ofFn b.dualBasis)

theorem rowsCast {I L : Type} {m n : ℕ} (s : CoverTable L) (o : I ≃ Fin m) (h : m = n) :
    rows s (o.trans (finCongr h)) = rows s o := by
  subst n
  rfl

variable {a : ℕ} [CharP F p] (c : CoverFacts) (main : GI.CFSG) (s : CoverTable F)
include hv hf

theorem spCertified (hF : Nat.card F = p^a) (ha : 1 ≤ a) (hn : 10 ≤ n)
    (w : CoverTable (StatedSp n F)) (d : Decoded hu w) :
    Certified hJ D hu b w (rows s (finSumFinEquiv (m := n) (n := n)))
      (symplectic hJ hi hd hp D c main s hF ha hn d.winner w).val := by
  have hq : 0 < p^a := pow_pos (Fact.out (p := p.Prime)).pos a
  have hc : Nat.card F ≤ (p^a)^2 := by rw [hF,sq]; exact Nat.le_mul_of_pos_right _ hq
  have v := viaCertified hJ hi hd hp D main (c.sp hF ha (by omega)) (c.sp_ladder hF ha hn)
    hq (by omega) (finSumFinEquiv.trans (finCongr (by omega))) hc w s hu b hv hf d
  rw [rowsCast] at v
  exact v

theorem suCertified (hF : Nat.card F = (p^a)^2) (ha : 1 ≤ a) (hn : 20 ≤ n)
    (w : CoverTable (StatedSU n (p^a) F)) (d : Decoded hu w) :
    Certified hJ D hu b w (rows s (Equiv.refl (Fin n)))
      (unitary hJ hi hd hp D c main s hF ha hn d.winner w).val := by
  have flag := Twist.Data.Unitary.ladder (fun j hj => c.su (n := j) hF ha hj) hF ha
    (show 16 ≤ n by omega)
  exact viaCertified hJ hi hd hp D main (c.su hF ha (by omega)) ⟨_,by decide,flag⟩
    (pow_pos (Fact.out (p := p.Prime)).pos a) hn (Equiv.refl _) hF.le w s hu b hv hf d

end Readout

end GI.LogSquared.Coordinates.Native
end
