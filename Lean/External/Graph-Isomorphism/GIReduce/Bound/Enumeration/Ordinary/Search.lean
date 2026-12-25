module

public import GIReduce.Bound.Enumeration.Ordinary.Prepared
public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Search

@[expose] public section

/-!
# Paying the restriction search and solvable radical computation

The factorial factor is charged directly to the single enumeration
allowance. The price of a request never contains this factorial.
-/

noncomputable section

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Tables GI.Tables.Fixed GI.Bound GI.Enumeration GI.Service
open GI.Vector.Homogeneous.Split.Atoms

variable {d m n : ℕ}

theorem enumeration_envelope (hd : 5 ≤ d) (hn : 16 ≤ n) :
    16 ≤ workScale d * n ∧ n ≤ workScale d * n ∧ d ≤ workScale d * n ∧
    d.factorial ≤ workScale d * n := by
  have hw := Nat.le_mul_of_pos_left n (work_pos d)
  have hs := Nat.le_mul_of_pos_right (workScale d) (show 0 < n by omega)
  exact ⟨hn.trans hw,hw,((Nat.le_add_right d 2).trans (degree_le_work hd)).trans hs,
    (factorial_le_work d).trans hs⟩

theorem compute_enumeration_priced (hd : 5 ≤ d) (hn : 16 ≤ n) (hm : m ≤ n^6) :
    computeCost d m ≤ computePrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_,hf⟩ := enumeration_envelope hd hn
  let W := workScale d * n
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have h := hm.trans (Nat.pow_le_pow_left hnw 6)
  have ha : m^2 + 1 ≤ W^13 := Size.plus h₂
    ((Nat.pow_le_pow_left h 2).trans_eq (pow_mul W 6 2).symm) (Size.one (by omega))
  rw [computePrice,Monomial.eval,← mul_pow]
  exact Size.up h₂ (Size.mul ((Nat.pow_le_pow_left ha 2).trans_eq (pow_mul W 13 2).symm)
    (rounds hw h hf)) (by decide)

end GI.Vector.Homogeneous.Terminal.Radical

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound GI.Enumeration
open GI.FiniteAlgebra.PermutationProgram

set_option exponentiation.threshold 32768

variable {p d m n : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

variable [DecidableEq P]

namespace Linear

variable (N)

theorem enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    units N ≤ (workScale d * n)^26716 := by
  obtain ⟨hw,hnw,hdw,_⟩ := enumeration_envelope hd hn.large
  let W := workScale d * n
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have hwN := widen hn hnw
  have hc := compression hw hwN.degree
  have hl := Size.add h₂ hwN.gens
    ((Nat.pow_le_pow_left hwN.degree 2).trans_eq (pow_mul W 6 2).symm)
  have hr := compute_enumeration_priced hd hn.large hn.degree
  rw [computePrice,Monomial.eval,← mul_pow] at hr
  have ht : N.width + 1 ≤ W^7 := Size.plus h₂ hwN.width (Size.one (by omega))
  have hv := Size.mul hr ((Nat.pow_le_pow_left ht 6).trans_eq (pow_mul W 7 6).symm)
  have hf := Operator.units (N.restrict (rows N)) (soluble N)
    (restrict hwN _ (short N)) hdw
  exact Size.plus h₂ (Size.plus h₂ (Size.mul hl hc) hv) hf

end Linear
end GI.Vector.Homogeneous.Terminal.Radical

namespace GI.Vector.Homogeneous.Relative

open GI.FiniteAlgebra GI.FiniteAlgebra.PermutationProgram GI.Vector.Homogeneous.Terminal
open GI.Tables GI.Bound GI.Enumeration

set_option exponentiation.threshold 32768

variable {p d u w v n : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

theorem denominator_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    A.denominatorCost ≤ denominatorPrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_⟩ := Radical.enumeration_envelope hd hn.large
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have h := Radical.widen hn hnw
  have hl := (Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul _ 6 2).symm
  have hc := Radical.compression hw h.degree
  have he := Radical.Linear.enumeration_priced _ hd (Radical.restrict hn _ A.compactRoots_bound)
  rw [denominatorPrice,Monomial.eval,← mul_pow]
  exact Size.plus h₂ he (Size.mul hl hc)

theorem denominator_full_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.readCost + A.denominatorCost ≤ denominatorFullPrice.eval (workScale d) n := by
  obtain ⟨hw,hnw,_⟩ := Radical.enumeration_envelope hd hn.large
  have h₂ := (by decide : 2 ≤ 16).trans hw
  have he := A.denominator_enumeration_priced hd hn
  rw [denominatorPrice,Monomial.eval,← mul_pow] at he
  have hr' := hr.trans (Nat.pow_le_pow_left hnw 12)
  have hc := Radical.compression hw (Radical.widen hn hnw).degree
  rw [denominatorFullPrice,Monomial.eval,← mul_pow]
  exact Size.plus h₂ (Size.mul hr' hc) he

end GI.Vector.Homogeneous.Relative

namespace GI.Vector.Homogeneous.Relative

open GI.Enumeration GI.Bound GI.FiniteAlgebra.PermutationProgram
open GI.FiniteAlgebra.Dispatch.Cost.Power
open GI.Vector.Homogeneous.Split

variable {p d n u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w v)

namespace EnumerationBase

variable (d : ℕ) (hn : 16 ≤ n)

def size : Base :=
  ⟨workScale d * n,hn.trans (Nat.le_mul_of_pos_left n (work_pos d))⟩

theorem measure : n ≤ (size d hn).value := Nat.le_mul_of_pos_left n (work_pos d)

theorem parameter : workScale d ≤ (size d hn).value :=
  Nat.le_mul_of_pos_right _ ((by decide : 0 < 16).trans_le hn)

theorem value (k : ℕ) :
    (size d hn).value^k = (Monomial.mk k k).eval (workScale d) n :=
  Nat.mul_pow _ _ _

end EnumerationBase

open EnumerationBase

theorem scan_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (xs : List N.G)
    (hx : xs.length ≤ Fintype.card P ^ 2) :
    A.scanCost xs ≤ scanPrice.eval (workScale d) n := by
  let B := size d hn.large
  have hp : p ≤ B.value := hn.characteristic.trans ((Nat.le_add_right d 2).trans
    ((degree_le_work hd).trans (parameter d hn.large)))
  have hm := hn.degree.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hw := hn.width.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hx' := hx.trans ((Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm)
  rw [scanCost,List.length_map,scanPrice,← value d hn.large 256]
  exact Expenses.labels_bound (B := B) hp hm hw hx'

set_option exponentiation.threshold 564 in
theorem prepare_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (s : List N.G)
    (hs : s.length ≤ Fintype.card P ^ 2) (t : List N.G)
    (ht : t.length ≤ Fintype.card P ^ 2) :
    A.prepareCost s t ≤ preparePrice.eval (workScale d) n := by
  let B := size d hn.large
  have hp : p ≤ B.value := hn.characteristic.trans ((Nat.le_add_right d 2).trans
    ((degree_le_work hd).trans (parameter d hn.large)))
  have hm := hn.degree.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hw := hn.width.trans (Nat.pow_le_pow_left (measure d hn.large) 6)
  have hm' : Fintype.card P ^ 2 ≤ B.value^12 :=
    (Nat.pow_le_pow_left hm 2).trans_eq (pow_mul _ 6 2).symm
  have hr : Atoms.budget d (Fintype.card P) ≤ B.value^13 := by
    rw [pow_succ]
    exact Nat.mul_le_mul hm'
      ((factorial_le_work d).trans (parameter d hn.large))
  unfold prepareCost scanCost
  rw [List.length_map,preparePrice,← value d hn.large 564]
  exact Expenses.both_bound (B := B) hp hm hw hr (ht.trans hm') (hs.trans hm')

end GI.Vector.Homogeneous.Relative

namespace GI.Vector.Homogeneous.Relative

set_option exponentiation.threshold 1024

open GI.Enumeration GI.Bound GI.Tables GI.FiniteAlgebra.PermutationProgram
open GI.Vector.Homogeneous.Terminal.Radical

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w t}

theorem growth_enumeration_priced (A : Relative N u w t) (hd : 5 ≤ d)
    (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.growthCost ≤ growthPrice.eval (workScale d) n := by
  let B := EnumerationBase.size d hn.large
  have h := EnumerationBase.measure d hn.large
  have hu : u ≤ N.dimension := by
    obtain ⟨M,_,he⟩ := A.model
    rw [N.dimension_eq,← he]
    exact LinearMap.finrank_le_finrank_of_injective M.diagonal_injective
  have hr' := compute_enumeration_priced hd hn.large hn.degree
  rw [computePrice,← EnumerationBase.value d hn.large 320] at hr'
  rw [growthPrice,← EnumerationBase.value d hn.large 520]
  exact CoreRates.stage_le (B := B) (hn.degree.trans (Nat.pow_le_pow_left h 6))
    (hn.width.trans (Nat.pow_le_pow_left h 6))
    ((hu.trans hn.dimension).trans (Nat.pow_le_pow_left h 6))
    (hn.gens.trans (Nat.pow_le_pow_left h 12)) (hr.trans (Nat.pow_le_pow_left h 12)) hr'

namespace CoreSearch

variable [DecidableEq P] (s : A.CoreSearch)

theorem finish_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    s.finishCost ≤ preparePrice.eval (workScale d) n := by
  unfold finishCost
  split
  · exact Nat.zero_le _
  exact A.prepare_enumeration_priced hd hn _ s.base.short _ (CoreRows.short _)

theorem round_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    s.roundCost ≤ roundPrice.eval (workScale d) n := by
  have hn' := (by decide : 2 ≤ 16).trans hn.large
  exact (Nat.add_le_add (A.scan_enumeration_priced hd hn _ s.base.short)
    ((Nat.add_le_add (A.growth_enumeration_priced hd hn hr) (s.finish_enumeration_priced hd hn)).trans
      (Monomial.plus_eval _ _ (work_pos d) hn'))).trans
        (Monomial.plus_eval _ _ (work_pos d) hn')

theorem walk_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12)
    (m : ℕ) (h : Nat.log 2 s.E.index < m) :
    walkCost m s h ≤ m * roundPrice.eval (workScale d) n := by
  induction m generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [walkCost,Nat.succ_mul,Nat.add_comm (m * _)]
    apply Nat.add_le_add (s.round_enumeration_priced hd hn hr)
    split
    · exact Nat.zero_le _
    exact ih _ _

end CoreSearch

variable [DecidableEq P] (A : Relative N u w t)

theorem coreWalk_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.coreWalkCost ≤ walkPrice.eval (workScale d) n := by
  have hn' := (by decide : 2 ≤ 16).trans hn.large
  have hm : Fintype.card P ^ 2 ≤ n^12 :=
    (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul _ 6 2).symm
  have he : Fintype.card P ^ 2 + 1 ≤ n^13 :=
    Size.plus hn' hm (Size.one ((by decide : 1 ≤ 2).trans hn'))
  rw [walkPrice,Monomial.product_eval]
  apply (CoreSearch.walk_enumeration_priced _ hd hn hr _ _).trans
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using he

end GI.Vector.Homogeneous.Relative

namespace GI.Vector.Homogeneous.Relative

open GI.Enumeration GI.Bound

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (A : Relative N u w t)

theorem findCore_enumeration_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.findCoreCost ≤ corePrice.eval (workScale d) n :=
  (Nat.add_le_add (A.denominator_full_enumeration_priced hd hn hr) (A.coreWalk_enumeration_priced hd hn hr)).trans
    (Monomial.plus_eval _ _ (work_pos d) ((by decide : 2 ≤ 16).trans hn.large))

end GI.Vector.Homogeneous.Relative

namespace GI.Faithful.Ordinary.Frame.Enumeration

open GI.Bound GI.Tables GI.Vector.Homogeneous

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}

def Prepared.algorithm (hd : 5 ≤ d) : Prepared.Search R t e Relative.corePrice :=
  fun _ A hn hr _ => ⟨A.findCore,A.findCoreCost,A.findCore_enumeration_priced hd hn hr⟩

end GI.Faithful.Ordinary.Frame.Enumeration
