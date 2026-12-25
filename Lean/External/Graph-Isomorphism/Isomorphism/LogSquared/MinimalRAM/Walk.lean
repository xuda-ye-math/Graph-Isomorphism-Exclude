module

public import Isomorphism.LogSquared.MinimalRAM.Lower

@[expose] public section

/-! # Searching down the fixed chief series with a bounded list -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

abbrev Index := Fin (length c)

def level (k : ℕ) : Subgroup c.group := (stage c k).group

instance normal (k : ℕ) : (level c k).Normal := (stage c k).normal

theorem ladder : Monotone (level c) := chain c

theorem between (i : Index c) : ChiefStep (level c i) (level c (i.val+1)) :=
  link c i.isLt

theorem level_gens (k : ℕ) : listGroup (gens c k) = level c k := generated c k

def back (i : Index c) (k : ℕ) : Index c :=
  ⟨i.val - (k+1),lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

def walk (i : Index c) : ℕ → List c.group
  | 0 => gens c (i.val+1)
  | k+1 => lower c (back c i k) (walk i k)

def trial (i : Index c) := walk c i i.val

theorem size (i : Index c) (k : ℕ) : (walk c i k).length ≤ m^2 := by
  cases k with
  | zero =>
    change (stage c (i.val+1)).gens.length ≤ _
    simpa only [Fintype.card_fin] using (stage c (i.val+1)).short
  | succ k => exact lower_short c _ _

structure Position (i : Index c) (M : Subgroup c.group) : Prop where
  above : c.denominator ≤ M
  spans : M ⊔ level c i = level c (i.val+1)
  separate : M ⊓ level c i ≤ c.denominator

theorem follows (i : Index c) (M : Subgroup c.group) [M.Normal] (pos : Position c i M)
    (perfect : Group.IsPerfect (sectionGroup c.denominator M)) (k : ℕ) (hk : k ≤ i.val) :
    listGroup (walk c i k) = M ⊔ level c (i.val-k) := by
  induction k with
  | zero => exact (level_gens c (i.val+1)).trans pos.spans.symm
  | succ k ih =>
    let j := back c i k
    have e : j.val+1 = i.val-k := by dsimp [j,back]; omega
    have h : listGroup (walk c i k) = M ⊔ level c (j.val+1) := by
      rw [e,ih (by omega)]
    have d : M ⊓ level c (j.val+1) ≤ c.denominator :=
      (inf_le_inf_left M (ladder c (by omega : j.val+1 ≤ i.val))).trans pos.separate
    exact lower_eq c j _ M perfect d h

theorem recovers (i : Index c) (M : Subgroup c.group) [M.Normal] (pos : Position c i M)
    (perfect : Group.IsPerfect (sectionGroup c.denominator M)) :
    listGroup (trial c i) = M := by
  rw [trial,follows c i M pos perfect i.val le_rfl,Nat.sub_self]
  exact sup_eq_left.mpr pos.above

end GI.LogSquared.MinimalRAM
end
