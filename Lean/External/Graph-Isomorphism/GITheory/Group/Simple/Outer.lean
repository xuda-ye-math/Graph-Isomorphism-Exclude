module

public import GITheory.Group.Simple.Reduction

@[expose] public section

/-!
# The kernel of the action on factors

An automorphism fixing the factor indices acts by automorphisms of
the individual groups. If all those automorphisms are inner, the
product automorphism is inner. Thus the outer coordinates detect the
index kernel modulo inner automorphisms.

The only external group-theoretic input needed below for short point
tests is the solvability of the outer automorphism group of each finite
nonabelian simple group. Its statement is a proposition, with no
instance or axiom introduced for it.
-/

namespace GI.Simple

universe u

def inner (T : Type*) [Group T] : Subgroup (MulAut T) :=
  (MulAut.conj (G := T)).range

instance inner_normal (T : Type*) [Group T] : (inner T).Normal where
  conj_mem := by
    rintro a ⟨x, rfl⟩ e
    refine ⟨e x, ?_⟩
    ext y
    simp [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]

abbrev Outer (T : Type*) [Group T] := MulAut T ⧸ inner T

def OuterSolvable : Prop :=
  ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    Group.IsSolvable (Outer T)

theorem outerSolvable_of_four
    (h : ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
      Subgroup.derivedSeries (Outer T) 4 = ⊥) : OuterSolvable.{u} :=
  fun T _ _ _ _ => (Group.isSolvable_def _).mpr ⟨4, h T⟩

variable {ι T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]

noncomputable abbrev FixedFactors (ι T : Type*) [Group T] [IsSimpleGroup T]
    [Group.IsPerfect T] := (factorPerm (ι := ι) (T := T)).ker

theorem fixed_moves (e : FixedFactors ι T) (i : ι) : Moves e.val i i := by
  have he := moves_factorPerm e.val i
  rwa [MonoidHom.mem_ker.mp e.property, Equiv.Perm.one_apply] at he

/-- A coordinate of the image depends only on the corresponding input
coordinate when all factors are fixed. -/
theorem fixed_eval (e : FixedFactors ι T) (i : ι) (g : ι → T) :
    e.val (fun _ => g i) i = e.val g i :=
  (fixed_moves e i).coordinate_eq _ _ rfl

noncomputable def coordinateEquiv (e : FixedFactors ι T) (i : ι) : MulAut T where
  toFun x := e.val (fun _ => x) i
  invFun x := e.val.symm (fun _ => x) i
  left_inv x := by
    have he := fixed_eval e⁻¹ i (e.val (fun _ => x))
    change e.val.symm (fun _ => e.val (fun _ => x) i) i = e.val.symm (e.val _) i at he
    rw [e.val.symm_apply_apply] at he
    exact he
  right_inv x := by
    have he := fixed_eval e i (e.val.symm (fun _ => x))
    rw [e.val.apply_symm_apply] at he
    exact he
  map_mul' x y := congrFun (map_mul e.val (fun _ => x) (fun _ => y)) i

noncomputable def coordinateAut (i : ι) : FixedFactors ι T →* MulAut T where
  toFun e := coordinateEquiv e i
  map_one' := by ext; rfl
  map_mul' e d := by
    ext x
    exact (fixed_eval e i (d.val (fun _ => x))).symm

theorem coordinateAut_eval (e : FixedFactors ι T) (i : ι) (g : ι → T) :
    coordinateAut i e (g i) = e.val g i := fixed_eval e i g

noncomputable def outerCoordinate (i : ι) : FixedFactors ι T →* Outer T :=
  (QuotientGroup.mk' (inner T)).comp (coordinateAut i)

theorem inner_of_coordinates (e : FixedFactors ι T)
    (h : ∀ i, outerCoordinate i e = 1) : e.val ∈ inner (ι → T) := by
  have hi (i : ι) : ∃ t, MulAut.conj t = coordinateAut i e :=
    (QuotientGroup.eq_one_iff (N := inner T) _).mp (h i)
  choose t ht using hi
  refine ⟨t, ?_⟩
  apply MulEquiv.ext
  intro g
  funext i
  rw [← coordinateAut_eval, ← ht]
  rfl

theorem coordinates_of_inner (e : FixedFactors ι T) (h : e.val ∈ inner (ι → T))
    (i : ι) : outerCoordinate i e = 1 := by
  obtain ⟨a, ha⟩ := h
  apply (QuotientGroup.eq_one_iff (N := inner T) _).mpr
  refine ⟨a i, ?_⟩
  apply MulEquiv.ext
  intro t
  change _ = e.val (fun _ => t) i
  rw [← ha]
  rfl

end GI.Simple
