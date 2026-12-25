module

public import Isomorphism.First.Quartic.First.Linear.Determined
public import GIMachine.First.Cap.Log
public import GIMachine.Graph.Rooted.Formula.Field

@[expose] public section

/-!
# A bit formula for both quotient size inequalities

The parameter power in the first comparison is capped at the upper
count. The other two factors are positive, so the result of the
comparison is unchanged. The exponent is polynomial in the unary
degree and every doubling is bounded by a transmitted integer.
-/

namespace GI.Quartic.Large.Linear.Size

open GI.RAM GI.RAM.Formula GI.RAM.First.Cap GI.Faithful GI.Faithful.Ordinary

def threshold (c : Rules) (d m top mean upper : ℕ) :=
  (top+mean+1) * (min upper (2^((Scales.mk d).r^2*c.ambient.param)) *
    (Nat.clog 2 m+1)^c.ambient.size)

theorem threshold_iff (c : Rules) (d m top mean upper : ℕ) :
    upper ≤ threshold c d m top mean upper ↔
      upper ≤ (top+mean+1)*c.ambient.eval (Scales.mk d).P (Nat.clog 2 m+1) := by
  rw [threshold,Bound.Monomial.eval,Scales.P,← Nat.pow_mul]
  let z := 2^((Scales.mk d).r^2*c.ambient.param)
  by_cases h : upper ≤ z
  · have scale (y : ℕ) (hy : upper ≤ y) :
        upper ≤ (top+mean+1)*(y*(Nat.clog 2 m+1)^c.ambient.size) :=
      hy.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    rw [min_eq_left h]
    exact iff_of_true (scale _ le_rfl) (scale _ h)
  rw [min_eq_right (le_of_not_ge h)]

def decideWord (c : Rules) (d : ℕ) (v : Bits) :=
  let top := field v 0
  let mean := field v 1
  let upper := field v 2
  let m := field v 3
  let yes := false :: true :: afterFields v 3
  if upper ≤ threshold c d m top mean upper then
    if top = 0 then
      if upper ≤ (d+2+Nat.clog 2 m)^c.index then yes else [true]
    else yes
  else [true]

theorem decide_word {α : Type} {Γ : Context α} {d : α → ℕ} {v : α → Bits}
    (c : Rules) (hd : Num Γ d) (hv : Word Γ v) :
    Word Γ (fun x => decideWord c (d x) (v x)) := by
  have ht := hv.headField
  have hm := hv.field (Num.const _ 1)
  have hu := hv.field (Num.const _ 2)
  have hl := log_num (hv.field (Num.const _ 3))
  have p := capped hu ((square hd).mul (Num.const _ c.ambient.param))
  have b := ((ht.add hm).add (Num.const _ 1)).mul
    (p.mul (fixed_power (hl.add (Num.const _ 1)) c.ambient.size))
  have y := (Word.const Γ [false,true]).append (hv.afterFields (Num.const _ 3))
  have no := Word.const Γ [true]
  have idx := fixed_power ((hd.add (Num.const _ 2)).add hl) c.index
  exact Word.iteLe hu b (Word.iteEq ht (Num.const _ 0) (Word.iteLe hu idx y no) y) no

variable {d : ℕ} {j : Internal d}

def packet (F : Frame j) (hd : 5 ≤ d) :=
  Codec.nat.put (F.topCount hd) ++ (Codec.nat.put (F.meanCount hd) ++
    (Codec.nat.put (F.upperCount hd) ++ ShortRead.Second.question j.measure (F.question hd).pureTop))

theorem decide_correct (c : Rules) (hd : 5 ≤ d) (F : Frame j) :
    decideWord c d (packet F hd) = mark F hd c := by
  simp only [decideWord,packet,ShortRead.Second.question,field_succ,field_zero,afterFields,
    marker_put,List.tail_cons,threshold_iff,mark,target]
  have h := fits_iff hd c F
  split_ifs <;> first | rfl | tauto

end GI.Quartic.Large.Linear.Size
