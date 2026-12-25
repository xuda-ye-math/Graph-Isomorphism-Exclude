module

public import GITheory.Auxiliary.Projection.Action
public import GIReduce.Position.Batches.SpanTest
public import GIReduce.Algebra.Finite.CyclicUnit

@[expose] public section

/-!
# Two unit corrections at a specified label

The first unit comes from a subspace equality. The second is recovered
by two linear systems on cyclic rows followed by a unit adjustment.
No enumeration of either unit group is needed.
-/

noncomputable section

namespace GI.Auxiliary.Projection

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

variable {G H : Type*} [Group G] [Group H] {A : Side F G V} {B : Side F H V}

variable {x y z : V}

namespace Side

variable {p k m n r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  [DecidableEq F] (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
  (A : Side F G V) (a : Basis (Fin m) F A.coeff)
  {D : Subalgebra F (RowEnd F V)} (e : Basis (Fin r) F D)
  (x y : V) (g : G)

omit [DecidableEq F] in
theorem rows_space : rowSpan F (cyclicRows e x) = space D x := by
  ext v
  rw [cyclicRows_correct,Submodule.mem_span_singleton,mem]
  exact ⟨fun ⟨u,hu⟩ => ⟨u.unop.val,u.unop.property,hu⟩,
    fun ⟨w,hw,h⟩ => ⟨op (⟨w,hw⟩ : D),h⟩⟩

def firstUnit := A.context.correction d a b (cyclicRows e x) (cyclicRows e y) g

variable {A} (h : Cross A.operators D)

include h in
theorem firstUnit_iff : (firstUnit d b A a e x y g).isSome ↔ g ∈ A.question D x y := by
  let : Module.Finite F D := Module.Finite.of_basis e
  rw [firstUnit,Context.correction_iff,rows_space,rows_space,aligns_iff h]

include h in
theorem firstUnit_some {u : A.coeffˣ} (hu : firstUnit d b A a e x y g = some u) :
    space D (push x (A.matrix (g,u))) = space D y := by
  have he := A.context.correction_some d a b _ _ _ hu
  rwa [rows_space,rows_space,map_space h] at he

def secondUnit (u : A.coeffˣ) :=
  cyclicUnit d e (Coordinates.fromBasis b) (push x (A.matrix (g,u))) y

def specified :=
  (firstUnit d b A a e x y g).bind fun u =>
    (secondUnit d b e x y g u).map (Prod.mk u)

theorem specified_some {t : A.coeffˣ × Dˣ} (ht : specified d b a e x y g = some t) :
    push (push x (A.matrix (g,t.1))) (extend t.2) = y := by
  obtain ⟨u,_,h'⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h'
  have he := cyclicUnit_correct d e (Coordinates.fromBasis b) (push x (A.matrix (g,u))) y
  rw [show cyclicUnit d e (Coordinates.fromBasis b) (push x (A.matrix (g,u))) y = _ from hv] at he
  exact he

include h in
theorem specified_iff : (specified d b a e x y g).isSome ↔ g ∈ A.question D x y := by
  constructor
  · intro hw
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hw
    exact ⟨t.1,t.2,specified_some _ _ _ _ _ _ _ ht⟩
  · intro hg
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((firstUnit_iff d b a e x y g h).mpr hg)
    rw [specified,hu,Option.bind_some,Option.isSome_map,secondUnit,cyclicUnit_iff,
      rows_space,rows_space]
    exact firstUnit_some d b a e x y g h hu

end Side

end GI.Auxiliary.Projection
