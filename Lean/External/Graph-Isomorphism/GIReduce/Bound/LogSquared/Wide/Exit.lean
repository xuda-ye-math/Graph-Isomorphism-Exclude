module

public import GIReduce.Bound.LogSquared.Wide.Bounds

@[expose] public section

/-!
# Finishing a frame with a small action on its remaining kernel

One cell intersection is sufficient. The top comparison uses the
original frame quotient. No copies of its cover enter the auxiliary
degree estimate. The polynomial reserve for the local operations is
a dialogue charge only.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} {F : Frame j} {w p : ℕ} {c : Rules}

structure Action (F : Frame j) (c : Rules) (w p : ℕ) where
  degree : ℕ
  perm : j.cover.group →* Perm degree
  joint : F.kernel ⊓ perm.ker = j.cover.denominator
  small : degree+1 ≤ size j w p
  localBound : degree+1 ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)

namespace Action
variable (A : Action F c w p) (hc : c.prices.bits = bits w p)

def data := base F w A.perm A.joint

include hc in
theorem ready : Room F c w A.data (size j w p) (width d w) :=
  room F w A.perm A.joint p le_rfl A.small (by rw [hc]) A.localBound

def query (e : ℕ) : Query (fun y : Packet F c w => y.val.Reply) j.Reply :=
  .charge ((size j w p)^e) <|
    (A.ready hc).meet j.numbered j.cover.relations (some j.left) (some j.right)

variable (e : ℕ) (f : ∀ y : Packet F c w, y.val.Reply)

theorem correct (ok : ∀ y ∈ (A.query hc e).requests f, y.val.Good (f y)) :
    j.Good ((A.query hc e).run f) := by
  have hr := j.cover.denominator_generated.trans j.cover.ker_project.symm
  have hx := (A.ready hc).meet_exact j.numbered _ hr (some j.left) (some j.right) f
  have hf (a : GeneratorCoset j.cover.group) (h : j.cover.denominator ≤ listGroup a.generators) :
      Vector.Homogeneous.Terminal.Stable j.cover.project.ker
        (GeneratorCoset.interpret (some a)).solutions := by
    rw [Vector.Homogeneous.Terminal.stable_iff,j.cover.ker_project]
    rintro _ he
    cases he
    exact h
  exact ⟨hx (hf _ j.left_full) (hf _ j.right_full) ok,
    ((A.ready hc).meet_trace j.numbered j.cover.relations (some j.left) (some j.right) f).1⟩

def exponent (w p : ℕ) := max 1 ((w+2+5*(p+2))*3)+1

theorem priced (hj : j.Compact) :
    (A.query hc e).localCost f ≤ LogSquaredBudget ((w+2)*e) ((p+2)*e) j.measure d ∧
    ((A.query hc e).requests f).length ≤ 1 ∧
    ∀ y ∈ (A.query hc e).requests f,
      d+2+y.val.sourceDegree ≤ (d+2+j.degree)^(exponent w p) := by
  have hx := ((A.ready hc).meet_trace j.numbered j.cover.relations
    (some j.left) (some j.right) f).2
  refine ⟨?_,hx.1,?_⟩
  · change (size j w p)^e + 0 ≤ _
    rw [Nat.add_zero,size,mul_pow,LogSquaredBudget.scale,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Scales.mk d).degree_le_P _) _)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) _)
  intro y hy
  have ht : d+2 ≤ (d+2+j.degree)^1 := by rw [pow_one]; omega
  have hd := (hx.2 y hy).trans ((Nat.pow_le_pow_left (Origin.degree w p hj) 3).trans_eq
    (pow_mul _ _ _).symm)
  exact Tables.Size.plus (by omega) ht hd

end Action
end Origin
end GI.LogSquared.Wide
