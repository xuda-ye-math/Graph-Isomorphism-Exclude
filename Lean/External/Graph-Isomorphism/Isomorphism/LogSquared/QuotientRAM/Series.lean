module

public import Isomorphism.LogSquared.QuotientRAM.Frame
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Advance

@[expose] public section

/-! # A chief chain above the supplied denominator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

def bottom : Node c where
  group := c.denominator
  normal := c.normal
  gens := (frame c).domain.reduce c.relations
  generated := ((frame c).domain.reduce_eq _).trans c.denominator_generated
  short := (frame c).domain.reduce_bound _

def advanceOne (u : Node c) : Node c :=
  if h : u.group = ⊤ then u else nextNode u h

theorem advances (u : Node c) (h : u.group ≠ ⊤) :
    ChiefStep u.group (advanceOne c u).group := by
  rw [advanceOne,dite_eq_right h]
  exact (refineHead (frame c) u (u.oneStep (frame c).domain (frame c).gens
    (frame c).generated h)).link.chief

def stage (j : ℕ) := (advanceOne c)^[j] (bottom c)

theorem next (j : ℕ) : stage c (j+1) = advanceOne c (stage c j) :=
  Function.iterate_succ_apply' _ _ _

theorem increases (j : ℕ) :
    (stage c j).group ≤ (stage c (j+1)).group := by
  rw [next]
  by_cases h : (stage c j).group = ⊤
  · rw [advanceOne,dite_eq_left h]
  exact (advances c _ h).strict.le

theorem chain : Monotone (fun i => (stage c i).group) :=
  monotone_nat_of_le_succ (increases c)

theorem bottom_le (j : ℕ) :
    c.denominator ≤ (stage c j).group := chain c (Nat.zero_le _)

theorem doubles (j : ℕ) (h : (stage c j).group ≠ ⊤) :
    2^(j+1) ≤ Nat.card (stage c (j+1)).group := by
  have lower : 2^j ≤ Nat.card (stage c j).group := by
    induction j with
    | zero => exact Nat.card_pos
    | succ k ih =>
      have hk : (stage c k).group ≠ ⊤ := fun e =>
        h (top_unique (e ▸ increases c k : ⊤ ≤ (stage c (k+1)).group))
      have hs : (stage c k).group < (stage c (k+1)).group := by
        rw [next]
        exact (advances c _ hk).strict
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih hk)).trans (subgroup_doubles hs)
  rw [next,pow_succ']
  exact (Nat.mul_le_mul_left 2 lower).trans (subgroup_doubles (advances c _ h).strict)

theorem stops : (stage c (m^2)).group = ⊤ := by
  by_contra h
  have a := doubles c _ h
  have b : Nat.card (stage c (m^2+1)).group ≤ Nat.card (frame c).G :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have t := card_bound (frame c)
  rw [Fintype.card_fin] at t
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)).not_ge
    (a.trans (b.trans t))

theorem hasTop : ∃ j, (stage c j).group = ⊤ := ⟨_,stops c⟩

def length := Nat.find (hasTop c)

theorem last : (stage c (length c)).group = ⊤ := Nat.find_spec (hasTop c)

theorem short : length c ≤ m^2 := Nat.find_min' (hasTop c) (stops c)

theorem before {j : ℕ} (hj : j < length c) : (stage c j).group ≠ ⊤ :=
  Nat.find_min (hasTop c) hj

theorem link {j : ℕ} (hj : j < length c) :
    ChiefStep (stage c j).group (stage c (j+1)).group := by
  rw [next]
  exact advances c _ (before c hj)

end GI.LogSquared.QuotientChief
end
