module

public import GIReduce.Bound.Ordinary.Diagonal.Paired
public import GIReduce.Bound.Ordinary.Linked.PriceLinked

@[expose] public section

/-!
# Charges and dimensions for detecting paired links

Each kernel test uses generators obtained on the original cover.
A disjoint sum has at most quadratic width in the diagonal input.
The check also tests independence after gathering equal kernels.
-/

namespace GI.Faithful.Linked.Paired

open GI.Bound GI.Faithful.Ordinary GI.Tables.Size

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ} (x : Paired d m s k n G Q)

def width := (x.diagonal 1 1).width

theorem minWidth : 2 ≤ x.width := (x.diagonal 1 1).minWidth

theorem dimensions :
    m+1 ≤ x.width ∧ s+1 ≤ x.width ∧ k+1 ≤ x.width ∧ n+1 ≤ x.width ∧
      x.generators.length ≤ x.width ∧ x.numbered.gens.length ≤ x.width := by
  obtain ⟨hm,hs,hk,hn,hg,hq⟩ := (x.diagonal 1 1).dimensions
  refine ⟨hm,hs,hk,?_,hg,hq⟩
  change n*n+1 ≤ x.width at hn
  rw [← sq] at hn
  exact (Nat.add_le_add_right (Nat.le_self_pow (by decide : 2 ≠ 0) n) 1).trans hn

private theorem double_width {w W : ℕ} (hw : 2 ≤ W) (h : w+1 ≤ W) : 2*w+1 ≤ W^2 := by
  have hx : 2*w+1 ≤ W+W := by omega
  exact hx.trans (plus hw (one (le_refl W)) (one (le_refl W)))

theorem parts_width : 2*k+1 ≤ x.width^3 :=
  (double_width x.minWidth x.dimensions.2.2.1).trans
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.minWidth) (by decide))

theorem sides_width : x.sides.width ≤ x.width^2 := by
  obtain ⟨hm,hs,hk,hn,hg,hq⟩ := x.dimensions
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) x.width
  exact x.sides.width_le ((x.diagonal 1 1).large.trans h) (hm.trans h) (hs.trans h)
    (double_width x.minWidth hk) (double_width x.minWidth hn) (hg.trans h) (hq.trans h)

theorem test_lists (i : Fin (2*k)) :
    (x.sides.rowGens i).length ≤ x.width^12 ∧
    (x.sides.regather.support i).length ≤ x.width^12 := by
  have h : x.sides.width^6 ≤ x.width^12 :=
    (Nat.pow_le_pow_left x.sides_width 6).trans_eq (pow_mul x.width 2 6).symm
  let y := x.sides.regather
  have hu : (y.support i).length ≤ y.width^6 :=
    y.fix_size _ ((one y.dimensions.2.2.2.2.1).trans
      (Nat.pow_le_pow_right y.positive (by decide))) _ (y.region_length _)
  exact ⟨(x.sides.rowGens_length i).trans h,hu.trans h⟩

def testFee (e : ℕ) := x.sides.width^(32+e)

def testPower (e : ℕ) (p : Monomial) := Perfect.raise p.asWork (2*(32+e))

theorem test_price {j : Internal d} {p : Monomial} (e : ℕ) (hd : 5 ≤ d)
    (hw : x.width ≤ p.eval (Scales.mk d).P j.measure) :
    x.testFee e ≤ (testPower e p).eval (Scales.mk d).F j.measure := by
  rw [testFee,testPower,Perfect.raise_eval,pow_mul]
  exact Nat.pow_le_pow_left (x.sides_width.trans (Nat.pow_le_pow_left
    (hw.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)) _)) _

end GI.Faithful.Linked.Paired
