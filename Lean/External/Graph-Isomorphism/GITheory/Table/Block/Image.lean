module

public import GITheory.Table.BoundedWork
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finite.Perm

@[expose] public section

/-!
# Listing the image of a permutation action up to a cap

An orbit search from the identity permutation retains one lift for each
distinct row permutation. The search uses generator products and equality
of explicit permutations. No factorial enumeration of all permutations is
needed. If it overflows, the order of the image exceeds the cap.
-/

namespace GI.Tables.Image

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]
    (ρ : RightAction G I) (s : List G) (hs : listGroup s = ⊤)

def action : RightAction G (Equiv.Perm I) where
  act π g := ρ.actEquiv g * π
  act_one π := by ext i; exact ρ.act_one _
  act_mul π g h := by rw [ρ.actEquiv_mul, mul_assoc]

def list (cap : ℕ) : Option (List G) := Bounded.representatives (action ρ) 1 s cap

def Covers (l : List G) := ∀ z, ∃ r ∈ l, ∀ i, ρ.act i r = ρ.act i z

include hs in
theorem covers {cap : ℕ} {l : List G} (h : list ρ s cap = some l) :
    l.length ≤ cap ∧ Covers ρ l := by
  obtain ⟨hl, hc⟩ := Bounded.representatives_valid h
  refine ⟨hl, fun z => ?_⟩
  obtain ⟨r, hr, he⟩ := hc.complete z (hs.symm ▸ Subgroup.mem_top _)
  exact ⟨r, hr, fun i => DFunLike.congr_fun he i⟩

theorem stage_bound (k : ℕ) :
    (Sift.stages (action ρ) 1 s k).length ≤ Nat.card ρ.toPerm.range := by
  have he : (Sift.reached (action ρ) 1 s k : Set (Equiv.Perm I)) ⊆ ρ.toPerm.range := by
    intro π hp
    obtain ⟨g, _, rfl⟩ := (Sift.mem_reached (action ρ) 1 s).mp hp
    refine ⟨g⁻¹, ?_⟩
    ext i
    exact (show ρ.act i (g⁻¹)⁻¹ = ρ.act i g by rw [inv_inv])
  have hm := Set.ncard_mono he
  rw [Set.ncard_coe_finset, Sift.reached_card, ← Nat.card_coe_set_eq] at hm
  exact hm

theorem complete {cap : ℕ} (h : Nat.card ρ.toPerm.range ≤ cap) :
    ∃ l, list ρ s cap = some l :=
  Bounded.representatives_complete fun k => le_trans (stage_bound ρ s k) h

theorem overflow {cap : ℕ} (h : list ρ s cap = none) : cap < Nat.card ρ.toPerm.range := by
  by_contra! hi
  obtain ⟨l, hl⟩ := complete ρ s hi
  cases h.symm.trans hl

end GI.Tables.Image
