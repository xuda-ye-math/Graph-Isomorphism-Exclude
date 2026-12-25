module

public import GITheory.Group.Blocks.Layer
public import GITheory.Group.Services.Search.OrbitKernel

@[expose] public section

/-!
# Executable terminal blocks for the entire domain

The initial partition is the orbit table. Every subsequent level
splits only large blocks, using the same ambient generator list.
After at most ⌈log₂ n⌉ levels all classes meet the cutoff.
-/

namespace GI.Service.Domain

open Partition

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def forest : ℕ → Partition D
  | 0 => D.orbits (1 : G →* G) s (hs.trans MonoidHom.ker_one.symm)
  | k+1 => (forest k).nextLevel s hs

theorem forest_zero : (D.forest s hs 0).r = D.ρ.orbitPartition ⊤ := by
  change D.ρ.orbitPartition (1 : G →* G).ker = _
  rw [MonoidHom.ker_one]

theorem forest_kernel : (D.forest s hs 0).K = ⊤ := by
  apply top_unique
  intro g _
  apply (RightAction.block_kernel (D.forest s hs 0).invariant _).mpr
  rw [D.forest_zero]
  exact fun x => ⟨g⁻¹,Subgroup.mem_top _,D.ρ.act_inv x g⟩

theorem forest_step (k : ℕ) :
    (D.forest s hs k).MaximalLevel (D.forest s hs (k+1)) :=
  (D.forest s hs k).nextLevel_maximal s hs

theorem forest_orbits (k : ℕ) : (D.forest s hs k).InsideOrbits := by
  induction k with
  | zero => exact (D.forest_zero s hs).le
  | succ k ih => exact (D.forest_step s hs k).admissible.1.trans ih

theorem forest_width (x : X) (k : ℕ) (hl : (D.forest s hs k).Large x) :
    2^k * (D.forest s hs k).width x ≤ Fintype.card X := by
  induction k with
  | zero => rw [pow_zero,one_mul]; exact (D.forest s hs 0).width_le _
  | succ k ih =>
    have he := D.forest_step s hs k
    have hx : (D.forest s hs k).Large x :=
      lt_of_lt_of_le hl (Nat.pow_le_pow_left (he.width_le x) 2)
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (he.half (D.forest_orbits s hs k) hx)).trans (ih hx)

def terminal := D.forest s hs (Nat.clog 2 (Fintype.card X))

theorem terminal_small (x : X) : (D.terminal s hs).width x ^ 2 ≤ Fintype.card X := by
  by_contra! hl
  let n := Fintype.card X
  have he : 2^(Nat.clog 2 n) * (D.terminal s hs).width x ≤ n := D.forest_width s hs x _ hl
  have hn : 0 < n := (D.terminal s hs).width_pos x |>.trans_le ((D.terminal s hs).width_le x)
  have hw : (D.terminal s hs).width x ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ hn
    rw [mul_one]
    exact (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) n)).trans he
  exact hl.not_ge ((Nat.pow_le_pow_left hw 2).trans hn)

variable {d : ℕ} (hc : GammaHat d G)
include hc

theorem forest_order (k : ℕ) :
    Nat.card (G ⧸ (D.forest s hs k).K) ≤ 2 ^ (levelBudget d (Fintype.card X) * k) := by
  induction k with
  | zero =>
    rw [← Subgroup.index_eq_card,D.forest_kernel,Subgroup.index_top,mul_zero,pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ,pow_add]
    exact (level_order (D.forest_step s hs k) hc (D.forest_orbits s hs k)).trans
      (Nat.mul_le_mul_right _ ih)

theorem terminal_log :
    Nat.clog 2 (Nat.card (G ⧸ (D.terminal s hs).K)) ≤
      levelBudget d (Fintype.card X) * Nat.clog 2 (Fintype.card X) :=
  Nat.clog_le_of_le_pow (D.forest_order s hs hc _)

end GI.Service.Domain
