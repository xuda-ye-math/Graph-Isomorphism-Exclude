module

public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Separating coordinates from a span membership test

Each generator is supplied by a handle. At one position of the
generator list, discard the generator if it belongs to the span of
the tail. Otherwise try the scalars until the remainder belongs to
that span. This only probes suffixes of the original list.
-/

namespace GI.Faithful.Layer

open FiniteAlgebra

structure Suffix (X K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  row : X → V
  scalars : List K
  full : ∀ k, k ∈ scalars
  check : List X → V → Bool
  correct : ∀ l z, check l z ↔ z ∈ rowSpan K (l.map row)

namespace Suffix

variable {X K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Suffix X K V) (x : X) (l : List X)

abbrev space := rowSpan K (l.map s.row)

def pivot (z : V) : K :=
  if s.check l (s.row x) then 0 else
    (s.scalars.find? fun a => s.check l (z - a • s.row x)).getD 0

theorem pivot_zero (h : s.row x ∈ s.space l) (z : V) : s.pivot x l z = 0 := by
  simp [pivot,(s.correct _ _).mpr h]

theorem tail {z : V} (hz : z ∈ s.space (x::l)) :
    z - s.pivot x l z • s.row x ∈ s.space l := by
  rw [space,List.map_cons,rowSpan_cons] at hz
  obtain ⟨a,v,hv,he⟩ := hz
  rw [pivot]
  split
  next h =>
    rw [zero_smul,sub_zero,he]
    exact (s.space l).add_mem ((s.space l).smul_mem a ((s.correct _ _).mp h)) hv
  next =>
    cases h : s.scalars.find? (fun a => s.check l (z - a • s.row x)) with
    | none =>
      have hm := (List.find?_eq_none.mp h a (s.full a))
      exact False.elim (hm ((s.correct _ _).mpr (by rw [he,add_sub_cancel_left]; exact hv)))
    | some b =>
      have hb := List.find?_some h
      exact (s.correct _ _).mp hb

theorem pivot_eq {z : V} (hz : z ∈ s.space (x::l)) {b : K}
    (hb : z - b • s.row x ∈ s.space l) (h0 : s.row x ∈ s.space l → b = 0) :
    s.pivot x l z = b := by
  by_contra hn
  have hm := (s.space l).sub_mem hb (s.tail x l hz)
  rw [sub_sub_sub_cancel_left,← sub_smul] at hm
  have hx := ((s.space l).smul_mem_iff (sub_ne_zero.mpr hn)).mp hm
  exact hn ((s.pivot_zero x l hx z).trans (h0 hx).symm)

theorem pivot_add {z w : V} (hz : z ∈ s.space (x::l)) (hw : w ∈ s.space (x::l)) :
    s.pivot x l (z+w) = s.pivot x l z + s.pivot x l w := by
  apply s.pivot_eq x l ((s.space _).add_mem hz hw)
  · rw [add_smul,add_sub_add_comm]
    exact (s.space l).add_mem (s.tail x l hz) (s.tail x l hw)
  · intro h
    rw [s.pivot_zero x l h,s.pivot_zero x l h,add_zero]

theorem pivot_smul (a : K) {z : V} (hz : z ∈ s.space (x::l)) :
    s.pivot x l (a • z) = a * s.pivot x l z := by
  apply s.pivot_eq x l ((s.space _).smul_mem a hz)
  · rw [mul_smul,← smul_sub]
    exact (s.space l).smul_mem a (s.tail x l hz)
  · intro h
    rw [s.pivot_zero x l h,mul_zero]

def read : List X → ℕ → V → K
  | [], _, _ => 0
  | x::xs, 0, z => s.pivot x xs z
  | x::xs, i+1, z => read xs i (z - s.pivot x xs z • s.row x)

theorem read_add (i : ℕ) {z w : V} (hz : z ∈ s.space l) (hw : w ∈ s.space l) :
    s.read l i (z+w) = s.read l i z + s.read l i w := by
  induction l generalizing i z w with
  | nil => simp [read]
  | cons x xs ih =>
    cases i with
    | zero => exact s.pivot_add x xs hz hw
    | succ i =>
      rw [read,read,read,s.pivot_add x xs hz hw,add_smul,add_sub_add_comm]
      exact ih i (s.tail x xs hz) (s.tail x xs hw)

theorem read_smul (i : ℕ) (a : K) {z : V} (hz : z ∈ s.space l) :
    s.read l i (a • z) = a * s.read l i z := by
  induction l generalizing i z with
  | nil => simp [read]
  | cons x xs ih =>
    cases i with
    | zero => exact s.pivot_smul x xs a hz
    | succ i =>
      rw [read,read,s.pivot_smul x xs a hz,mul_smul,← smul_sub]
      exact ih i (s.tail x xs hz)

theorem separates {z : V} (hz : z ∈ s.space l) (h : ∀ i < l.length, s.read l i z = 0) :
    z = 0 := by
  induction l generalizing z with
  | nil => simpa [space,rowSpan] using hz
  | cons x xs ih =>
    have h0 : s.pivot x xs z = 0 := h 0 (Nat.succ_pos _)
    have ht := s.tail x xs hz
    rw [h0,zero_smul,sub_zero] at ht
    refine ih ht fun i hi => ?_
    have he := h (i+1) (Nat.succ_lt_succ hi)
    rwa [read,h0,zero_smul,sub_zero] at he

def probe (ht : s.space l = ⊤) (i : ℕ) : V →ₗ[K] K where
  toFun := s.read l i
  map_add' _ _ := s.read_add l i (ht.ge Submodule.mem_top) (ht.ge Submodule.mem_top)
  map_smul' a _ := s.read_smul l i a (ht.ge Submodule.mem_top)

def coords (ht : s.space l = ⊤) : Coordinates K V where
  gens := l.map s.row
  tests := (List.range l.length).map (s.probe l ht)
  spans := ht
  separates _ h := s.separates l (ht.ge Submodule.mem_top)
    fun i hi => h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

theorem size (ht : s.space l = ⊤) :
    (s.coords l ht).gens.length = l.length ∧ (s.coords l ht).tests.length = l.length := by
  simp [coords]

end Suffix
end GI.Faithful.Layer
