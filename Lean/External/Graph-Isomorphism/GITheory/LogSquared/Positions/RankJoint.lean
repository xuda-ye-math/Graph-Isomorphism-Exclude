module

public import GITheory.LogSquared.Positions.RankMatrix

@[expose] public section

/-!
# Simultaneous rank and field costs for arbitrary irreducible linear groups
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {M : Subgroup (J ⧸ center J)}

variable [Finite V] [Finite E]

theorem multiplicity [Group.IsPerfect J] [M.Normal]
    (hj : Linear.Primitive J) (hn : MinimalNormal M) :
    ∃ m, ∃ U : Submodule E V, Test.Constituent (fixed M) U ∧
      2 ≤ m ∧ finrank E V = m * finrank E U ∧ Narrow M m := by
  have := hj.1.nontrivial
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule (algebra (fixed M)) V)
  have := isSimpleModule_iff_isAtom.mpr hS
  have h : Linear.Clifford.Normalized (action (fixed M)) J := by
    intro g b
    exact ⟨⟨_,Subgroup.Normal.conj_mem (H := fixed M) b.val b.property g⟩,rfl⟩
  obtain ⟨m,⟨e⟩⟩ := Linear.Clifford.copies S (h.homogeneous hj S)
  have hm := multiple hj hn S hS e
  exact ⟨m,_,constituent _ _ hS,hm,dimension _ _ e,matrix_bound hj hn hm S e⟩

theorem exp_le : RankThrough.permExponent ≤ exponent := by
  unfold exponent
  omega

theorem exp_pos : 0 < exponent :=
  lt_of_lt_of_le (Nat.mul_pos (by decide) CFSG.Scale.outerPower_pos) exp_le

omit [Finite V] in
theorem perfect (main : CFSG) {w : ℕ} (hw : 12 ≤ w)
    (hb : Nat.clog 2 cap ≤ w) (hq : 2 * Nat.clog 2 (Nat.card E) ≤ w) :
    PerfectProfiles E exponent w := by
  intro W _ _ _ H _ hi ih I _ T _ _ _ _ p hp
  by_cases hk : p.ker ≤ center H
  · exact RankDelete.central hi ih p hp hk exp_pos hq
  obtain ⟨N,_,hn,hk'⟩ := choose_layer p hp hk
  obtain ⟨m,U,hU,hm,hd,hu⟩ := multiplicity hi hn
  let _ : FiniteDimensional E W := Module.Finite.of_finite
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU.nonzero
  rw [hd]
  exact combine p hp main hn hk' hm finrank_pos hw hb hu
    (ih _ (fixed_proper hn) U hU)

def scale := 14 + Nat.clog 2 cap

theorem joint (main : CFSG) (hi : Linear.Irreducible J.subtype) :
    ProfileBound J (finrank E V) exponent (scale * Nat.clog 2 (Nat.card E)) := by
  have hq : 0 < Nat.clog 2 (Nat.card E) := Nat.clog_pos (by decide) Finite.one_lt_card
  have h : scale ≤ scale * Nat.clog 2 (Nat.card E) := Nat.le_mul_of_pos_right _ hq
  have hs : 12 ≤ scale := by unfold scale; omega
  have hw := hs.trans h
  have hb : Nat.clog 2 cap ≤ scale := Nat.le_add_left _ _
  intro I _ T _ _ _ _ p hp
  exact ProfileBound.of_perfect main exp_le hw
    (perfect main hw (hb.trans h) (Nat.mul_le_mul_right _ (le_trans (by decide) hs))) hi p hp

end RankLayer

end GI.LogSquared.Positions
end

