module

public import GIReduce.Algebra.Finite.Roots

@[expose] public section

/-!
# Ordered factorization by levels

At each step every unsplit leaf is retained, and each proper split emits
the divisor before its quotient. Thus the leaf order agrees exactly with
the depth-first factorization. Positive degree bounds both the number of
entries and the degree of each polynomial at every intermediate level.
-/

noncomputable section

namespace GI.RAM.Quartic.Factor

open Polynomial GI.FiniteAlgebra

variable {K : Type*} [Field K] [DecidableEq K] {e : ℕ}
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] (b : Fin e → K) (f : K[X])

def branch : List K[X] :=
  match properFactor p b f with
  | none => [f]
  | some g => [g, f / g]

def level : ℕ → List K[X]
  | 0 => [f]
  | n+1 => (level n).flatMap (branch p b)

theorem level_fixed (h : properFactor p b f = none) (n : ℕ) :
    level p b f n = [f] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [level,ih]
    simp [branch,h]

theorem level_split {g : K[X]} (h : properFactor p b f = some g) (n : ℕ) :
    level p b f (n+1) = level p b g n ++ level p b (f / g) n := by
  induction n with
  | zero => simp [level,branch,h]
  | succ n ih =>
    conv => lhs; rw [level,ih,List.flatMap_append]
    rfl

theorem level_size (hf : 0 < f.natDegree) (n : ℕ) :
    (level p b f n).length ≤ f.natDegree ∧
      ∀ g ∈ level p b f n, g.natDegree ≤ f.natDegree := by
  induction n generalizing f with
  | zero =>
    rw [level]
    exact ⟨hf,fun _ hg => le_of_eq (congrArg natDegree (List.mem_singleton.mp hg))⟩
  | succ n ih =>
    cases h : properFactor p b f with
    | none =>
      rw [level_fixed p b f h]
      exact ⟨hf,fun _ hg => le_of_eq (congrArg natDegree (List.mem_singleton.mp hg))⟩
    | some g =>
      rw [level_split p b f h]
      obtain ⟨hd,hg,hlt⟩ := properFactor_some b h
      have hf0 : f ≠ 0 := by rintro rfl; simp at hf
      have hg0 := ne_zero_of_dvd_ne_zero hf0 hd
      have he := EuclideanDomain.mul_div_cancel' hg0 hd
      have hq0 : f / g ≠ 0 := right_ne_zero_of_mul (he ▸ hf0)
      have hdg : f.natDegree = g.natDegree + (f / g).natDegree :=
        (congrArg natDegree he.symm).trans (natDegree_mul hg0 hq0)
      obtain ⟨hl,hl'⟩ := ih g hg
      obtain ⟨hr,hr'⟩ := ih (f / g) (by omega)
      refine ⟨?_,fun u hu => ?_⟩
      · rw [List.length_append]
        exact (Nat.add_le_add hl hr).trans_eq hdg.symm
      · rcases List.mem_append.mp hu with hu | hu
        · exact (hl' u hu).trans hlt.le
        · exact (hr' u hu).trans (by omega)

theorem level_factors (n : ℕ) :
    (splitAux p b n f).factors =
      (level p b f n).map (fun g => g * C g.leadingCoeff⁻¹) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [splitAux]
    cases h : properFactor p b f with
    | none =>
      rw [level_fixed p b f h]
      rfl
    | some g =>
      rw [level_split p b f h,List.map_append,← ih,← ih]
      rfl

theorem level_candidates (hf : 0 < f.natDegree) :
    rootCandidates p b f =
      (level p b f f.natDegree).map (fun g => -(g.coeff 0 * g.leadingCoeff⁻¹)) := by
  rw [rootCandidates,FiniteAlgebra.factor,ite_eq_right hf.ne',level_factors,List.map_map]
  simp only [Function.comp_def,coeff_mul_C]

end GI.RAM.Quartic.Factor
