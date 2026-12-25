module

public import GIReduce.Algebra.Finite.Kernel

@[expose] public section

/-!
# Basis extraction from a possibly redundant spanning list

At a new coordinate, keep the first row with a nonzero entry and continue
on the projected kernel. This is also the conversion from a prime-field
spanning list of a subspace to a basis over a larger coefficient field.
-/

namespace GI.FiniteAlgebra

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem rowSpan_range (xs : List V) : rowSpan K xs = Submodule.span K (Set.range xs.get) := by
  unfold rowSpan
  congr 1
  ext x
  exact List.mem_iff_get

theorem rowSpan_cons (x : V) (xs : List V) (z : V) :
    z ∈ rowSpan K (x :: xs) ↔ ∃ a : K, ∃ y ∈ rowSpan K xs, z = a • x + y := by
  have h : {z | z ∈ x :: xs} = insert x {z | z ∈ xs} := by ext; simp
  rw [rowSpan, h, Submodule.mem_span_insert]
  rfl

theorem independent_cons {x : V} {xs : List V} (h : LinearIndependent K xs.get)
    (hx : x ∉ rowSpan K xs) : LinearIndependent K (x :: xs).get := by
  rw [rowSpan_range] at hx
  have he : (x :: xs).get = Fin.cons x xs.get := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp
  rw [he]
  exact h.finCons hx

theorem linearOnSpace_of_linearMap (c : V →ₗ[K] K) (S : Submodule K V) :
    LinearOnSpace S c :=
  ⟨c.comp S.subtype, fun _ _ => rfl⟩

variable [DecidableEq K]

def echelon (xs : List V) : List (V →ₗ[K] K) → List V
  | [] => []
  | c :: cs =>
    let ys := echelon (projectRows c xs) cs
    match xs.find? (fun x => decide (c x ≠ 0)) with
    | none => ys
    | some x => x :: ys

theorem echelon_length (xs : List V) (cs : List (V →ₗ[K] K)) :
    (echelon xs cs).length ≤ cs.length := by
  induction cs generalizing xs with
  | nil => exact le_rfl
  | cons c cs ih =>
    have h := ih (projectRows c xs)
    rw [echelon, List.length_cons]
    split
    · exact Nat.le_succ_of_le h
    · exact Nat.succ_le_succ h

theorem echelon_correct (xs : List V) (cs : List (V →ₗ[K] K))
    (sep : ∀ z ∈ rowSpan K xs, (∀ c ∈ cs, c z = 0) → z = 0) :
    let ys := echelon xs cs
    rowSpan K ys = rowSpan K xs ∧ LinearIndependent K ys.get := by
  induction cs generalizing xs with
  | nil =>
    rw [echelon]
    let : IsEmpty (Fin ([] : List V).length) := ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
    refine ⟨?_, linearIndependent_empty_type⟩
    have h : rowSpan K xs = ⊥ := eq_bot_iff.mpr (fun z hz => sep z hz (by simp))
    rw [h]
    simp [rowSpan]
  | cons c cs ih =>
    let zs := projectRows c xs
    have hz (z : V) : z ∈ rowSpan K zs ↔ z ∈ rowSpan K xs ∧ c z = 0 :=
      projectRows_correct (linearOnSpace_of_linearMap c (rowSpan K xs)) le_rfl z
    have sep' (z : V) (hm : z ∈ rowSpan K zs) (hh : ∀ d ∈ cs, d z = 0) : z = 0 := by
      obtain ⟨hx,hc⟩ := (hz z).mp hm
      exact sep z hx (by simpa [hc] using hh)
    obtain ⟨hsp, hi⟩ := ih zs sep'
    rw [echelon]
    dsimp only
    split
    next hn =>
      have he : zs = xs := by rw [show zs = projectRows c xs from rfl, projectRows, hn]
      exact ⟨hsp.trans (by rw [he]), hi⟩
    next x hx =>
      have hne : c x ≠ 0 := of_decide_eq_true (List.find?_some
        (p := fun y => decide (c y ≠ 0)) hx)
      have hm := row_mem (K := K) (List.mem_of_find?_eq_some hx)
      refine ⟨?_, independent_cons hi (by rw [hsp, hz]; exact fun h => hne h.2)⟩
      ext z
      change z ∈ rowSpan K (x :: echelon zs cs) ↔ _
      rw [rowSpan_cons, hsp]
      constructor
      · rintro ⟨a,y,hy,rfl⟩
        exact (rowSpan K xs).add_mem ((rowSpan K xs).smul_mem a hm) ((hz y).mp hy).1
      · intro h
        let a := c z / c x
        refine ⟨a, z - a • x, (hz _).mpr ⟨(rowSpan K xs).sub_mem h
          ((rowSpan K xs).smul_mem a hm), ?_⟩, (add_sub_cancel _ _).symm⟩
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]

variable {n : ℕ}

noncomputable def basisRows (b : Basis (Fin n) K V) (xs : List V) : List V :=
  echelon xs ((List.finRange n).map b.coord)

theorem basisRows_correct (b : Basis (Fin n) K V) (xs : List V) :
    let ys := basisRows b xs
    ys.length ≤ n ∧ rowSpan K ys = rowSpan K xs ∧ LinearIndependent K ys.get := by
  refine ⟨by simpa [basisRows] using echelon_length xs ((List.finRange n).map b.coord), ?_⟩
  apply echelon_correct
  intro z _ h
  exact b.ext_elem fun i => by
    rw [map_zero, Finsupp.zero_apply]
    exact h (b.coord i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

end GI.FiniteAlgebra
