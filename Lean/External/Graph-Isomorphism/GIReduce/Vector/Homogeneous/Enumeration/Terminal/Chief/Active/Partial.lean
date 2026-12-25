module

public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Partial linear equations on a listed subspace

Only the values of the chosen tests have to agree with the target,
and a solution must lie in the span of the supplied rows. Homogenizing
with one extra scalar permits the same elimination and normalization
order as for a full coordinate equation.
-/

namespace GI.FiniteAlgebra.Partial

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (xs : List V) (ts : List (V →ₗ[F] F)) (b : V)

def augment (F : Type) [Field F] [Module F V] (xs : List V) : List (F × V) :=
  (1,0) :: xs.map (LinearMap.inr F F V)

theorem mem_augment (z : F × V) : z ∈ rowSpan F (augment F xs) ↔ z.2 ∈ rowSpan F xs := by
  rw [augment, rowSpan_cons, Coordinates.rowSpan_image]
  constructor
  · rintro ⟨a,y,⟨v,hv,rfl⟩,rfl⟩
    simpa [Prod.smul_mk] using hv
  · intro h
    exact ⟨z.1,(0,z.2),⟨z.2,h,rfl⟩,by simp [Prod.smul_mk]⟩

variable [DecidableEq F]

def equations : List (F × V →ₗ[F] F) :=
  ts.map fun c => c.comp (Coordinates.homogeneous LinearMap.id b)

def rows : List (F × V) :=
  kernelRows (augment F xs) ((equations ts b).map fun (c : F × V →ₗ[F] F) => ⇑c)

theorem rows_correct (z : F × V) :
    z ∈ rowSpan F (rows xs ts b) ↔ z.2 ∈ rowSpan F xs ∧ ∀ c ∈ ts, c z.2 = z.1 • c b := by
  have h (f : F × V → F) (hf : f ∈ (equations ts b).map fun (c : F × V →ₗ[F] F) => ⇑c) : LinearOnSpace ⊤ f := by
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  rw [rows,kernelRows_correct h le_top,mem_augment]
  refine and_congr_right fun _ => ?_
  simp only [equations,List.map_map,List.forall_mem_map,Function.comp_apply,LinearMap.comp_apply,
    Coordinates.homogeneous,LinearMap.sub_apply,LinearMap.snd_apply,LinearMap.id_apply,
    LinearMap.smulRight_apply,LinearMap.fst_apply,map_sub,map_smul,sub_eq_zero]

def solve : Option V :=
  ((rows xs ts b).find? fun z => decide (z.1 ≠ 0)).map fun z => z.1⁻¹ • z.2

def pick : V := (solve xs ts b).getD 0

theorem pick_spec (h : ∃ x ∈ rowSpan F xs, ∀ c ∈ ts, c x = c b) :
    pick xs ts b ∈ rowSpan F xs ∧ ∀ c ∈ ts, c (pick xs ts b) = c b := by
  unfold pick solve
  cases he : (rows xs ts b).find? fun z => decide (z.1 ≠ 0) with
  | none =>
    rw [List.find?_eq_none] at he
    have hk : rowSpan F (rows xs ts b) ≤ (LinearMap.fst F F V).ker := by
      apply Submodule.span_le.mpr
      intro z hz
      exact LinearMap.mem_ker.mpr (of_not_not fun hne => he z hz (decide_eq_true hne))
    obtain ⟨x,hx,hc⟩ := h
    have hm := (rows_correct xs ts b (1,x)).mpr ⟨hx,by simpa using hc⟩
    exact (one_ne_zero (LinearMap.mem_ker.mp (hk hm))).elim
  | some z =>
    have hn := List.find?_some he
    simp only [decide_eq_true_eq] at hn
    obtain ⟨hz,hc⟩ := (rows_correct xs ts b z).mp (row_mem (List.mem_of_find?_eq_some he))
    refine ⟨Submodule.smul_mem _ _ hz,?_⟩
    intro c hct
    change c (z.1⁻¹ • z.2) = c b
    rw [map_smul,hc _ hct, inv_smul_smul₀ hn]

end GI.FiniteAlgebra.Partial
