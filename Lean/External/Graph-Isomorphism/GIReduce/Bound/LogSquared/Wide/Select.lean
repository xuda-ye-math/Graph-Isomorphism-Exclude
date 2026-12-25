module

public import GIReduce.Bound.LogSquared.Wide.Orbit
public import GIReduce.Bound.Ordinary.Linear.Mean

@[expose] public section

/-!
# A computable choice of the second coordinate

Use no auxiliary points for a pure top. Otherwise use the action
on denominator orbits when it passes the separation and degree tests.
The degree test uses the mean rather than the inaccessible maximum.
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide
open GI.Faithful
variable {G L : Type} [Group G] [Group L] {d D q k s : ℕ} {μ : G →* L}
open GI.Bound GI.Faithful.Ordinary
namespace Origin
variable {j : Internal d} {F : Frame j} {w p : ℕ} {c : Rules}

variable (F : Frame j) (c : Rules) (w p : ℕ) (hd : 5 ≤ d)

def pureTest := F.generators.all ((domain j).member j.cover.relations)

theorem pure_iff : pureTest F ↔ F.kernel = j.cover.denominator := by
  rw [le_antisymm_iff (a := F.kernel),and_iff_left F.full,← F.generated,pureTest,
    List.all_eq_true,listGroup,Subgroup.closure_le]
  simp only [Service.Domain.member_iff,j.cover.denominator_generated]
  rfl

def empty (h : F.kernel = j.cover.denominator) : Action F c w p where
  degree := 0
  perm := 1
  joint := le_antisymm (inf_le_left.trans h.le) (le_inf F.full (fun _ _ => rfl))
  small := (by decide : 1 ≤ 16).trans (j.min_measure.trans (lower w p j).1)
  localBound := Nat.mul_pos (Nat.succ_pos _) (c.base.pos (Nat.succ_pos _) (Nat.succ_pos _))

def allowance := (F.meanCount hd+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1)

theorem allowance_le :
    allowance F c hd ≤ (F.maxLog+1)*c.base.eval (d+2) (Nat.clog 2 j.measure+1) := by
  rw [allowance,F.meanCount_eq]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ F.mean_bound)

def orbit (hs : separates j F) (ht : count j+1 ≤ allowance F c hd) : Action F c w p where
  degree := count j
  perm := visible j
  joint := (separates_iff j F).mp hs
  small := (Nat.succ_le_succ (count_le j)).trans (j.header.1.trans (lower w p j).1)
  localBound := ht.trans (allowance_le F c hd)

def choose : Option (Action F c w p) :=
  if h : pureTest F then some (empty F c w p ((pure_iff F).mp h))
  else if h : count j+1 ≤ allowance F c hd then
    if e : separates j F then some (orbit F c w p hd e h) else none
  else none

def Residual : Prop :=
  j.cover.denominator < F.kernel ∧
    (allowance F c hd < count j+1 ∨ j.cover.denominator < F.kernel ⊓ (visible j).ker)

theorem failure : choose F c w p hd = none ↔ Residual F c hd := by
  have h := le_inf F.full (killed j)
  rw [Residual,lt_iff_le_and_ne,lt_iff_le_and_ne (a := j.cover.denominator)
    (b := F.kernel ⊓ (visible j).ker),and_iff_right F.full,and_iff_right h]
  unfold choose
  split
  · rename_i hp
    simp [(pure_iff F).mp hp]
  rename_i hp
  have he := mt (pure_iff F).mpr hp
  rw [and_iff_right (Ne.symm he)]
  split
  · rename_i hs
    rw [or_iff_right (not_lt.mpr hs)]
    split
    · rename_i hx
      simp [(separates_iff j F).mp hx]
    rename_i hx
    exact iff_of_true rfl (Ne.symm (mt (separates_iff j F).mpr hx))
  exact iff_of_true rfl (Or.inl (lt_of_not_ge ‹_›))

end Origin
end GI.LogSquared.Wide
