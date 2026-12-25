module

public import GITheory.Algebra.Finite.Affine.Window
public import GIReduce.Algebra.Finite.Transport.End
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# Projection lifts and the window by linear equations

For the upper endpoint R let H be the projection given by normal
reduction onto R. A candidate T must send H into the required subspace
and agree with H modulo the cut. These two operator equations compute a
lift. A third homogeneous equation computes the indeterminacy space.
-/

namespace GI.FiniteAlgebra.Dispatch

open Module Transport

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
    (a : Coordinates F V) (rs : List V)

def onto : End F V := 1 - reduceRows rs a.tests

theorem onto_mem (v : V) : onto a rs v ∈ rowSpan F rs :=
  sub_reduceRows rs a.tests v

theorem onto_fix {v : V} (hv : v ∈ rowSpan F rs) : onto a rs v = v := by
  rw [onto,LinearMap.sub_apply,(reduceRows_iff a rs _).mpr hv,sub_zero]
  rfl

def constraint (ls : List V) : End F (End F V) :=
  LinearMap.mulLeftRight F (reduceRows ls a.tests,onto a rs)

theorem constraint_apply (ls : List V) (T : End F V) (v : V) :
    constraint a rs ls T v = reduceRows ls a.tests (T (onto a rs v)) := rfl

theorem constraint_ker (ls : List V) (T : End F V) :
    constraint a rs ls T = 0 ↔ T ∈ window (rowSpan F rs) (rowSpan F ls) := by
  constructor
  · intro h v hv
    have he := LinearMap.congr_fun h v
    rw [constraint_apply,onto_fix a rs hv] at he
    exact (reduceRows_iff a ls _).mp he
  · intro h
    exact LinearMap.ext fun v => (reduceRows_iff a ls _).mpr (h _ (onto_mem a rs v))

variable (us : List V)

def requirements : End F V →ₗ[F] (End F V × End F V) :=
  (constraint a (rs ++ us) rs).prod (constraint a (rs ++ us) us)

theorem requirements_exact (T : End F V) :
    requirements a rs us T = (0,constraint a (rs ++ us) us 1) ↔
      Projects (rowSpan F us) (rowSpan F rs) T := by
  change (constraint a (rs ++ us) rs T,constraint a (rs ++ us) us T) = _ ↔ _
  rw [Prod.mk.injEq,eq_comm (a := constraint a (rs ++ us) us T),
    ← sub_eq_zero (a := constraint a (rs ++ us) us 1),← map_sub,constraint_ker,constraint_ker,rowSpan_append]
  exact ⟨fun h v hv => ⟨h.1 v hv,h.2 v hv⟩,
    fun h => ⟨fun v hv => (h v hv).1,fun v hv => (h v hv).2⟩⟩

variable [FiniteDimensional F V]

def lift : End F V :=
  (a.endomorphisms.solve a.endomorphisms.double (requirements a rs us)
    (0,constraint a (rs ++ us) us 1)).getD 0

theorem lift_correct : Projects (rowSpan F us) (rowSpan F rs) (lift a rs us) := by
  obtain ⟨T,hT⟩ := Projects.exists_for (rowSpan F us) (rowSpan F rs)
  exact (requirements_exact _ _ _ _).mp (a.endomorphisms.solve_getD _ _ _
    ⟨T,(requirements_exact _ _ _ _).mpr hT⟩)

def windowRows (ls : List V) : List (End F V) :=
  kernelRows a.endomorphisms.gens (a.endomorphisms.tests.map fun (c : End F V →ₗ[F] F) =>
    ⇑(c.comp (constraint a rs ls)))

theorem windowRows_exact (ls : List V) :
    rowSpan F (windowRows a rs ls) = window (rowSpan F rs) (rowSpan F ls) := by
  let fs := a.endomorphisms.tests.map fun (c : End F V →ₗ[F] F) => ⇑(c.comp (constraint a rs ls))
  have he (f : End F V → F) (hf : f ∈ fs) : LinearOnSpace ⊤ f := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hf
    exact linearOnSpace_of_linearMap _ _
  ext T
  rw [windowRows,kernelRows_correct he le_top,a.endomorphisms.spans,
    and_iff_right Submodule.mem_top,← constraint_ker]
  constructor
  · exact fun h => a.endomorphisms.separates _ fun c hc =>
      h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
  · intro h f hf
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hf
    exact (congrArg c h).trans (map_zero c)

theorem windowRows_length (ls : List V) :
    (windowRows a rs ls).length = a.tests.length * a.gens.length := by
  rw [windowRows,kernelRows_length,a.end_lengths.1]

end GI.FiniteAlgebra.Dispatch
