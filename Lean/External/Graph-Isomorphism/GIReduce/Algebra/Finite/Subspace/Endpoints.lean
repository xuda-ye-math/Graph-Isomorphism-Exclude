module

public import GIReduce.Algebra.Finite.Subspace.Lift
public import GIReduce.Algebra.Finite.Transport.Engine

@[expose] public section

/-!
# Endpoints of a subspace transport problem

Transport on a stable cut computes the action on the intersection.
Transport on its quotient computes the action on the sum with the cut.
Both conditions are necessary and survive restriction to a coset.
-/

namespace GI.FiniteAlgebra.Dispatch

open Transport

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P]

structure Rows (N : Frame.{u,v} p P) : Type (max u v) where
  rs : List N.V
  ts : List N.V

namespace Rows

variable {N : Frame.{u,v} p P} (x : Rows N)

abbrev A := rowSpan (ZMod p) x.rs
abbrev B := rowSpan (ZMod p) x.ts

def solutions : Set N.G := {g | N.action.subspaces.act x.A g = x.B}

theorem closed : TernaryClosed x.solutions := by
  intro g h k hg hh hk
  change N.action.subspaces.act x.A (g*h⁻¹*k) = x.B
  rw [RightAction.act_mul,RightAction.act_mul,show N.action.subspaces.act x.A g = x.B from hg,
    (N.action.subspaces.act_eq_iff _ _ h).mp hh]
  exact hk

def restrict (s : List N.G) (w : N.G) : Rows (N.restrict s) :=
  ⟨x.rs,x.ts.map (N.action.act w⁻¹)⟩

theorem shifted (s : List N.G) (w : N.G) :
    (x.restrict s w).B = N.action.subspaces.act x.B w⁻¹ :=
  rowSpan_map _ _

theorem restrict_exact (s : List N.G) (w : N.G) : (x.restrict s w).solutions =
    {g : listGroup s | g.val*w ∈ x.solutions} := by
  ext g
  change N.action.subspaces.act x.A g.val = (x.restrict s w).B ↔
    N.action.subspaces.act x.A (g.val*w) = x.B
  rw [shifted,RightAction.act_mul,RightAction.act_eq_iff _ _ _ w,eq_comm]

variable (C : N.Cut)

def inner (rs : List N.V) : List C.U :=
  Coordinates.innerRows (RowSpace.intersect N.coords rs C.rows) C.U (by
    rw [RowSpace.intersect_span]
    exact inf_le_right)

theorem inner_span (rs : List N.V) :
    (rowSpan (ZMod p) (inner C rs)).map C.U.subtype = rowSpan (ZMod p) rs ⊓ C.U := by
  rw [inner,Coordinates.innerRows_span,RowSpace.intersect_span]

def interior : Rows C.lower := ⟨inner C x.rs,inner C x.ts⟩

def exterior : Rows C.upper := ⟨x.rs.map C.U.mkQ,x.ts.map C.U.mkQ⟩

theorem interior_iff (g : N.G) :
    g ∈ (x.interior C).solutions ↔
    N.action.subspaces.act (x.A ⊓ C.U) g = x.B ⊓ C.U := by
  change (rowSpan (ZMod p) (inner C x.rs)).map ((N.action.subaction C.U C.stable).act g) =
    rowSpan (ZMod p) (inner C x.ts) ↔ _
  rw [← (Submodule.map_injective_of_injective C.U.subtype_injective).eq_iff,← Submodule.map_comp,
    show C.U.subtype.comp ((N.action.subaction C.U C.stable).act g) = (N.action.act g).comp C.U.subtype from rfl,
    Submodule.map_comp,inner_span,inner_span]
  rfl

theorem exterior_iff (g : N.G) :
    g ∈ (x.exterior C).solutions ↔
    N.action.subspaces.act (x.A ⊔ C.U) g = x.B ⊔ C.U := by
  change (rowSpan (ZMod p) (x.rs.map C.U.mkQ)).map ((N.action.quotient C.U C.stable).act g) =
    rowSpan (ZMod p) (x.ts.map C.U.mkQ) ↔ _
  rw [Coordinates.rowSpan_image,Coordinates.rowSpan_image,← Submodule.map_comp,
    show ((N.action.quotient C.U C.stable).act g).comp C.U.mkQ = C.U.mkQ.comp (N.action.act g) from rfl,
    Submodule.map_comp,← (Submodule.comap_injective_of_surjective C.U.mkQ_surjective).eq_iff,
    Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ,
    LinearRight.subspaces_act,Submodule.map_sup,← N.action.subspaces_act C.U,C.stable]

def endpoints : Set N.G := (x.interior C).solutions ∩ (x.exterior C).solutions

theorem endpoints_iff (g : N.G) :
    g ∈ x.endpoints C ↔ N.action.subspaces.act (x.A ⊓ C.U) g = x.B ⊓ C.U ∧
    N.action.subspaces.act (x.A ⊔ C.U) g = x.B ⊔ C.U :=
  and_congr (x.interior_iff C g) (x.exterior_iff C g)

theorem move_inf (A : Submodule (ZMod p) N.V) (g : N.G) :
    N.action.subspaces.act (A ⊓ C.U) g = N.action.subspaces.act A g ⊓ C.U := by
  rw [LinearRight.subspaces_act,Submodule.map_inf _ (N.action.bijective g).1,
    ← N.action.subspaces_act C.U,C.stable]
  rfl

theorem move_sup (A : Submodule (ZMod p) N.V) (g : N.G) :
    N.action.subspaces.act (A ⊔ C.U) g = N.action.subspaces.act A g ⊔ C.U := by
  rw [LinearRight.subspaces_act,Submodule.map_sup,← N.action.subspaces_act C.U,C.stable]
  rfl

theorem projects : x.solutions ⊆ x.endpoints C := by
  intro g h
  apply (x.endpoints_iff C g).mpr
  rw [move_inf,move_sup,show N.action.subspaces.act x.A g = x.B from h]
  exact ⟨rfl,rfl⟩

end Rows
end GI.FiniteAlgebra.Dispatch
