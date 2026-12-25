module

public import GIReduce.Vector.Affine.Induced.Rows

@[expose] public section

/-!
# Row transport and separation

The same paired sifting data invert the subgroup embedding on every
valid argument. The action on rows is a wreath action even through
several field extensions and summand restrictions.
-/

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.Position.Batches GI.Faithful

variable [DecidableEq P] (C : N.Restriction)

def lifts : Lifts C.embed (listGroup C.child.gens) :=
  Lifts.compute C.child.numbered.toPerm N.numbered.toPerm
    C.child.numberedDomain.faithful N.numberedDomain.faithful C.embed C.child.gens

def route (i : C.Row) (g : N.G) : C.child.G :=
  C.lifts.pick (C.rep i * g * (C.rep (C.outer.act i g))⁻¹)

theorem route_eq (i : C.Row) (g : N.G) :
    C.embed (C.route i g) = C.rep i * g * (C.rep (C.outer.act i g))⁻¹ := by
  apply C.lifts.maps
  rw [C.child.generated,Subgroup.map_top]
  exact C.move i g

theorem route_one (i : C.Row) : C.route i 1 = 1 := by
  apply C.faithful
  rw [C.route_eq,map_one,C.outer.act_one,mul_one,mul_inv_cancel]

theorem route_mul (i : C.Row) (g h : N.G) :
    C.route i (g*h) = C.route i g * C.route (C.outer.act i g) h := by
  apply C.faithful
  rw [map_mul,C.route_eq,C.route_eq,C.route_eq,C.outer.act_mul]
  group

def row (v : N.V) (i : C.Row) := C.project (N.action.act (C.rep i)⁻¹ v)

theorem row_act (v : N.V) (i : C.Row) (g : N.G) :
    C.row (N.action.act g v) (C.outer.act i g) =
      C.child.action.act (C.route i g) (C.row v i) := by
  rw [row,row,← C.equivariant,C.route_eq,← N.action.act_mul,← N.action.act_mul]
  congr 2
  group

theorem row_zero (hs : N.action.Simple) (v : N.V) (h : ∀ i, C.row v i = 0) : v = 0 := by
  by_contra hv
  have hz : LinearMap.ker C.project = ⊤ := by
    apply N.action.orbit_forces hs hv
    intro g
    let i := C.number (C.name g⁻¹)
    have he : C.name (C.rep i) = C.name g⁻¹ := C.number.symm_apply_apply _
    obtain ⟨x,hx⟩ := (C.name_eq _ _).mp he
    rw [inv_inv] at hx
    have hg : g = (C.rep i)⁻¹ * C.embed x := by rw [hx,inv_mul_cancel_left]
    rw [LinearMap.mem_ker,hg,N.action.act_mul,C.equivariant]
    exact (congrArg (C.child.action.act x) (h i)).trans (map_zero _)
  have := C.child.dimension_pos_iff.mp C.positive
  obtain ⟨y,hy⟩ := exists_ne (0 : C.child.V)
  obtain ⟨w,rfl⟩ := C.onto y
  exact hy (LinearMap.mem_ker.mp (hz.ge Submodule.mem_top))

theorem separate (hs : N.action.Simple) (v u : N.V) :
    (∀ i, C.row v i = C.row u i) ↔ v = u := by
  refine ⟨fun h => sub_eq_zero.mp (C.row_zero hs _ ?_),fun e i => by rw [e]⟩
  intro i
  rw [row,map_sub,map_sub]
  exact sub_eq_zero.mpr (h i)

theorem compare (hs : N.action.Simple) (v u : N.V) (g : N.G) :
    (∀ i, C.child.action.act (C.route i g) (C.row v i) = C.row u (C.outer.act i g)) ↔
    N.action.act g v = u := by
  simp only [← C.row_act]
  rw [← C.separate hs]
  have surj : Function.Surjective (fun i => C.outer.act i g) :=
    fun i => ⟨C.outer.act i g⁻¹,C.outer.inv_act i g⟩
  exact (surj.forall (p := fun i => C.row (N.action.act g v) i = C.row u i)).symm

end Restriction
end GI.Vector.Affine.Frame
