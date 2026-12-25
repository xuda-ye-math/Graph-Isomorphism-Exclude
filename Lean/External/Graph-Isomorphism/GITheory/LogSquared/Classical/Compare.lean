module

public import GITheory.LogSquared.Classical.Listed

@[expose] public section

/-!
# Comparing lines by coordinates

Test the cross products against a spanning list of the dual. The
algorithm never compares submodules or searches through the field.
-/

namespace GI.LogSquared.Classical.Natural
open Module Submodule GI.FiniteAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {forms : List (Dual K V)} {x y : V}

theorem separates (hs : Spans K forms) (hx : x ≠ 0) :
    ∃ f ∈ forms, f x ≠ 0 := by
  by_contra! h
  let e : Dual K V →ₗ[K] K := Dual.eval K V x
  have hle : span K {f | f ∈ forms} ≤ LinearMap.ker e :=
    span_le.mpr fun f hf => LinearMap.mem_ker.mpr (h f hf)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hx
  have hz : f x = 0 := LinearMap.mem_ker.mp (hle (by rw [hs]; exact Submodule.mem_top))
  exact zero_ne_one (hz.symm.trans hf)

variable [DecidableEq V]

def equalLine (forms : List (Dual K V)) (x y : V) : Bool :=
  forms.all fun f => decide (f x • y = f y • x)

theorem equalLine_iff (hs : Spans K forms) (hx : x ≠ 0) (hy : y ≠ 0) :
    equalLine forms x y = true ↔ K ∙ x = K ∙ y := by
  simp only [equalLine,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨f,hf,hn⟩ := separates hs hx
    have he : ((f x)⁻¹ * f y) • x = y := by
      rw [mul_smul,← h f hf,inv_smul_smul₀ hn]
    have hnz : (f x)⁻¹ * f y ≠ 0 := by
      intro hz
      rw [hz,zero_smul] at he
      exact hy he.symm
    exact span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ hnz,he⟩
  intro h f _
  obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp h
  change (c : K) • x = y at hc
  rw [← hc,map_smul,smul_eq_mul,smul_comm,mul_smul]

variable {J : Type*} [Group J] (Q : ProjectiveRight K J V)

def discard (forms : List (Dual K V)) (x : V) : List J → List J
  | [] => []
  | r::l => r :: (discard forms x l).filter (fun t =>
      !equalLine forms (Q.act t x) (Q.act r x))

theorem discard_eq [DecidableEq (Submodule K V)] (hs : Spans K forms) (hx : x ≠ 0)
    (l : List J) : discard Q forms x l = Sift.prune Q.subspaces (K ∙ x) l := by
  have hn (t : J) : Q.act t x ≠ 0 := fun he => hx ((Q.act t).injective (he.trans (map_zero _).symm))
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [discard,Sift.prune,ih]
    congr 2
    funext t
    apply Bool.eq_iff_iff.mpr
    simp [← equalLine_iff hs (hn t) (hn r),line_move]

def search (forms : List (Dual K V)) (x : V) (s : List J) : ℕ → List J
  | 0 => [1]
  | i+1 => discard Q forms x (Sift.expand s (search forms x s i))

theorem search_eq [DecidableEq (Submodule K V)] (hs : Spans K forms) (hx : x ≠ 0)
    (s : List J) (i : ℕ) : search Q forms x s i = lineReps Q x s i := by
  unfold lineReps
  induction i with
  | zero => rfl
  | succ i ih => rw [search,Sift.stages,ih,discard_eq Q hs hx]

end GI.LogSquared.Classical.Natural

