module

public import GIReduce.Table.Fixed.Joint.Conjugate
public import GITheory.Table.Label.LocalAut

@[expose] public section

/-!
# Sparse labels from a numbered simple factor

The direct product is never listed. The point domain consists of
two disjoint unions of its coordinate groups. The number of
generators of one simple factor is used only to prove a local order
bound. No generators of its automorphism group are required.
-/

namespace GI.Tables.Fixed.Joint

open GI.ChiefStep GI.Tables.Label

variable {H T : Type} [Group H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d s a b r : ℕ} {x : Section d s H}

namespace Sparse

variable (e : T ≃ Fin b)

omit [Group.IsPerfect T] in
include e in
theorem two : 2 ≤ b := by
  let : Finite T := Finite.of_injective e e.injective
  have h : 1 < Nat.card T := Finite.one_lt_card
  rwa [Nat.card_congr e,Nat.card_fin] at h

def marker : T :=
  let u : Fin b := ⟨0,by have := two e; omega⟩
  let v : Fin b := ⟨1,two e⟩
  if e 1 = u then e.symm v else e.symm u

omit [Group.IsPerfect T] in
theorem nontrivial : marker e ≠ 1 := by
  unfold marker
  dsimp only
  split
  · rename_i h
    intro he
    have hf := congrArg e he
    rw [e.apply_symm_apply,h] at hf
    exact Nat.one_ne_zero (congrArg Fin.val hf)
  · rename_i h
    exact fun he => h ((congrArg e he).symm.trans (e.apply_symm_apply _))

variable (f : sectionGroup x.B x.U ≃* (Fin a → T)) (ha : 1 ≤ a)

def columnBy (u : ℕ) (h : Nat.card (MulAut T) ≤ u ∨
    ∃ l : List T, listGroup l = ⊤ ∧ b ^ l.length ≤ u) : Column x :=
  letI := e.decidableEq
  let δ := x.conjugation f
  let ρ := Factors.points δ (marker e) (nontrivial e) e
  { n := a * b
    points := ρ
    m := a
    parents := Factors.parents δ (marker e) (nontrivial e)
    layer := Factors.layer δ (marker e) (nontrivial e) e
    active := Finset.univ
    width := Nat.clog 2 u
    mode := .standard (.listed (by
      intro j
      apply le_trans _ (Nat.le_pow_clog (by decide) u)
      rcases h with ho | ⟨l,hl,hr⟩
      · exact (Factors.aut_order δ (marker e) (nontrivial e) e j).trans ho
      exact (Factors.local_order δ (marker e) (nontrivial e) e j l hl).trans hr))
    positive := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact Nat.mul_pos ha (by have := two e; omega)
    stable := preserves_of_act fun _ _ _ _ => Finset.mem_univ _
    detect := by
      intro g hg
      have hh : g ∈ ρ.toPerm.ker := (ρ.ker_iff_fixed _).mpr fun y =>
        (ρ.mem_atPoints _ _).mp hg.2 y (Finset.mem_univ _)
      exact x.kernel_le f ⟨hg.1,Factors.same_kernel δ (marker e) (nontrivial e) e hh⟩ }

variable (hs : ∃ l : List T, listGroup l = ⊤ ∧ l.length ≤ r)

def column : Column x :=
  columnBy e f ha (b ^ r) (.inr (by
    obtain ⟨l,hl,hr⟩ := hs
    exact ⟨l,hl,Nat.pow_le_pow_right (by have := two e; omega) hr⟩))

def labels := (column e f ha hs).labels

theorem degree : (labels e f ha hs).n = 2 * (a * b) := rfl

theorem width : (labels e f ha hs).width = Nat.clog 2 (b ^ r) := rfl

theorem clusters : (labels e f ha hs).m = 2 * a := rfl

end Sparse

end GI.Tables.Fixed.Joint
