module

public import GITheory.Group.Wilson.Action.Triangular.Flag

@[expose] public section

/-!
# Transporting a flag through Weyl turns

The two zero-weight coordinates have the same level. The extra shear
in the second Weyl involution is confined to that level, so conjugation
only permutes the levels of this flag.
-/

namespace GI.Wilson.Triangular

open Point

/-- The levels of the flag, increasing from the first pivot to the last. -/
def level : Point → ℕ
  | m4 => 0 | bm4 => 1 | am4 => 2 | am3 => 3 | am2 => 4
  | bm3 => 5 | m3 => 6 | bm2 => 7 | m2 => 8 | bp1 => 9
  | m1 => 10 | am1 => 11 | z | az => 12
  | p1 => 13 | ap1 => 14 | p2 => 15 | bm1 => 16 | p3 => 17
  | bp2 => 18 | ap2 => 19 | bp3 => 20 | ap3 => 21
  | ap4 => 22 | bp4 => 23 | p4 => 24

def opposite (i : Point) : ℕ := 24 - level i

theorem level_le (i : Point) : level i ≤ 24 := by cases i <;> decide

theorem opposite_lt (i j : Point) : opposite i < opposite j ↔ level j < level i := by
  have := level_le i
  have := level_le j
  unfold opposite
  omega

def pull (r : Point → ℕ) (i : Point) : ℕ := r (first (second i))

def pulled : ℕ → (Point → ℕ) → Point → ℕ
  | 0, r => r
  | k+1, r => pulled k (pull r)

variable {F : Type*} [Field F] [CharP F 2]
  {r : Point → ℕ} {g : Ambient F} {n : ℕ}

theorem Depth.turn_conj (hz : r z = r az) (hg : Depth (pull r) n g) :
    Depth r n (turn F * g * (turn F)⁻¹) := by
  intro x i hx
  let y : Space F := (turn F)⁻¹ x
  have hy (j : Point) (hj : r i + n ≤ pull r j) : y j = 0 := by
    change swap (fun k => x (first k)) j = 0
    cases j <;> try exact hx _ hj
    change x az + x z = 0
    change r i + n ≤ r az at hj
    rw [hx az hj,hx z (hz.symm ▸ hj),add_zero]
  have hgy (j : Point) (hj : pull r j = r i) : g y j = y j :=
    hg y j fun k hk => hy k (hj ▸ hk)
  have he : turn F (g y) i = turn F y i := by
    change swap (g y) (first i) = swap y (first i)
    cases i <;> try exact hgy _ rfl
    exact congrArg₂ (· + ·) (hgy az rfl) (hgy z hz)
  change turn F (g y) i = x i
  rw [he]
  exact congrFun ((turn F).apply_symm_apply x) i

theorem Depth.spin (hz : r z = r az) (k : ℕ) (hg : Depth (pulled k r) n g) :
    Depth r n (Wilson.spin F k g) := by
  induction k generalizing r with
  | zero =>
    rw [spin_zero]
    exact hg
  | succ k ih =>
    have he : Wilson.spin F (k+1) g =
        turn F * Wilson.spin F k g * (turn F)⁻¹ := by
      simp only [Wilson.spin,pow_succ',mul_inv_rev,mul_assoc]
    rw [he]
    exact Depth.turn_conj hz (ih (r := pull r) hz hg)

end GI.Wilson.Triangular
