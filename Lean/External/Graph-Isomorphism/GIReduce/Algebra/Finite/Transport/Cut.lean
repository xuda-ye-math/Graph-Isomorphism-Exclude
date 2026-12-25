module

public import GIReduce.Algebra.Finite.Transport.Frame
public import GIReduce.Algebra.Finite.FixedRows

@[expose] public section

/-!
# Restricting to an invariant subspace and its quotient

Both coordinate systems can use the original separating forms. The
subspace uses the supplied spanning rows. The quotient applies the
original forms after the linear normal form modulo those rows.
-/

namespace GI.FiniteAlgebra

open Module

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]

namespace Coordinates

variable (a : Coordinates F V) (rs : List V)

def innerRows (U : Submodule F V) (h : rowSpan F rs ≤ U) : List U :=
  rs.attach.map fun x => ⟨x.val,h (row_mem x.property)⟩

theorem innerRows_map (U : Submodule F V) (h : rowSpan F rs ≤ U) :
    (innerRows rs U h).map U.subtype = rs := by
  rw [innerRows,List.map_map]
  exact (List.attach_map_val (l := rs) (f := id)).trans (List.map_id _)

theorem innerRows_span (U : Submodule F V) (h : rowSpan F rs ≤ U) :
    (rowSpan F (innerRows rs U h)).map U.subtype = rowSpan F rs := by
  rw [← rowSpan_image,innerRows_map]

def inside : Coordinates F (rowSpan F rs) where
  gens := innerRows rs _ le_rfl
  tests := a.tests.map fun c => c.comp (rowSpan F rs).subtype
  spans := by
    apply Submodule.map_injective_of_injective (rowSpan F rs).subtype_injective
    rw [innerRows_span,Submodule.map_subtype_top]
  separates x h := Subtype.ext (a.separates x.val fun c hc =>
    h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

variable [DecidableEq F]

def sectionMap : (V ⧸ rowSpan F rs) →ₗ[F] V :=
  (rowSpan F rs).liftQ (reduceRows rs a.tests)
    (reduceRows_zero rs a.tests (fun z _ => a.separates z))

theorem section_right (x : V ⧸ rowSpan F rs) :
    (rowSpan F rs).mkQ (a.sectionMap rs x) = x := by
  obtain ⟨v,rfl⟩ := (rowSpan F rs).mkQ_surjective x
  symm
  exact (Submodule.Quotient.eq _).mpr (sub_reduceRows rs a.tests v)

def outside : Coordinates F (V ⧸ rowSpan F rs) where
  gens := a.gens.map (rowSpan F rs).mkQ
  tests := a.tests.map fun c => c.comp (a.sectionMap rs)
  spans := by
    rw [rowSpan_image,a.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)
  separates x h := by
    apply Function.LeftInverse.injective (a.section_right rs)
    rw [map_zero]
    exact a.separates _ fun c hc => h _ (List.mem_map.mpr ⟨c,hc,rfl⟩)

theorem cut_lengths :
    (a.inside rs).gens.length = rs.length ∧
    (a.outside rs).gens.length = a.gens.length ∧
    (a.inside rs).tests.length = a.tests.length ∧
    (a.outside rs).tests.length = a.tests.length := by
  simp [inside,innerRows,outside]

end Coordinates

namespace LinearRight

def subaction (ρ : LinearRight F G V) (U : Submodule F V) (hu : ρ.Stable U) :
    LinearRight F G U where
  act g := (ρ.act g).restrict fun x hx => (hu g).le ⟨x,hx,rfl⟩
  act_one x := Subtype.ext (ρ.act_one x.val)
  act_mul g h x := Subtype.ext (ρ.act_mul g h x.val)

theorem factors_subaction (ρ : LinearRight F G V) (U : Submodule F V) (hu : ρ.Stable U) :
    ρ.Factors (ρ.subaction U hu) := fun _ hg v => Subtype.ext (hg v.val)

theorem factors_quotient (ρ : LinearRight F G V) (U : Submodule F V) (hu : ρ.Stable U) :
    ρ.Factors (ρ.quotient U hu) := by
  intro g hg x
  obtain ⟨v,rfl⟩ := U.mkQ_surjective x
  exact congrArg U.mkQ (hg v)

end LinearRight

namespace Dispatch.Frame

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] {N : Frame p P}

structure Cut (N : Frame p P) where
  rows : List N.V
  stable : N.action.Stable (rowSpan (ZMod p) rows)
  nonzero : rowSpan (ZMod p) rows ≠ ⊥
  proper : rowSpan (ZMod p) rows ≠ ⊤

namespace Cut

variable (C : N.Cut)

abbrev U := rowSpan (ZMod p) C.rows

def lower := N.changeVia (N.action.subaction C.U C.stable) (N.coords.inside C.rows)
  (N.action.factors_solvable N.solvable _ (N.action.factors_subaction C.U C.stable))
def upper :=
  let _ := Finite.of_surjective C.U.mkQ C.U.mkQ_surjective
  N.changeVia (N.action.quotient C.U C.stable) (N.coords.outside C.rows)
    (N.action.factors_solvable N.solvable _ (N.action.factors_quotient C.U C.stable))

theorem lower_pos : 0 < C.lower.dimension :=
  C.lower.dimension_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr C.nonzero)

theorem upper_pos : 0 < C.upper.dimension :=
  C.upper.dimension_pos_iff.mpr (Submodule.Quotient.nontrivial_iff.mpr C.proper)

theorem sum_eq : C.lower.dimension + C.upper.dimension = N.dimension := by
  rw [dimension_eq,dimension_eq,dimension_eq,add_comm]
  exact C.U.finrank_quotient_add_finrank

theorem lower_lt : C.lower.dimension < N.dimension :=
  C.sum_eq ▸ Nat.lt_add_of_pos_right C.upper_pos

theorem upper_lt : C.upper.dimension < N.dimension :=
  C.sum_eq ▸ Nat.lt_add_of_pos_left C.lower_pos

theorem lower_abelian (ha : N.Abelian) : C.lower.Abelian := by
  intro g _ h _
  apply LinearMap.ext
  intro x
  exact Subtype.ext (LinearMap.congr_fun (ha g (Subgroup.mem_top _) h (Subgroup.mem_top _)) x.val)

theorem upper_abelian (ha : N.Abelian) : C.upper.Abelian := by
  intro g _ h _
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := C.U.mkQ_surjective x
  exact congrArg C.U.mkQ (LinearMap.congr_fun
    (ha g (Subgroup.mem_top _) h (Subgroup.mem_top _)) v)

end Cut
end Dispatch.Frame
end GI.FiniteAlgebra
