module

public import GIReduce.Vector.Affine.Digit.Equation

@[expose] public section

/-!
# Markings of right cosets

Mark Dg when some element of that coset carries the selected source
pair to the prescribed vector on its new row. Right multiplication
transports markings whenever it transports the entire source tuple.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open GI.FiniteAlgebra Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d}

namespace Restriction

open GI.FiniteAlgebra.Transport

variable [DecidableEq P] {C : N.Restriction} {v : N.V}

namespace Problem.Violation

variable {T : C.Problem v} (z : T.Violation)

abbrev D := (listGroup z.digit.gens).map z.L.subtype

theorem below : z.D ≤ z.L := Subgroup.map_subtype_le _

theorem size : z.D.index ≤ max 1 d * N.dimension := by
  rw [D,Subgroup.index_map_subtype]
  exact Nat.mul_le_mul z.digit.small z.row_index

def hits (w : N.V) (g : T.S) :=
  C.child.action.act (C.route z.i g.val) z.x = C.row w (T.outer.act z.i g)

def marked (w : N.V) (g : T.S) := ∃ a ∈ z.D, z.hits w (a*g)

theorem same (w : N.V) (g h : T.S) (he : g*h⁻¹ ∈ z.D) :
    z.marked w g ↔ z.marked w h := by
  constructor
  · rintro ⟨a,ha,hg⟩
    refine ⟨a*(g*h⁻¹),z.D.mul_mem ha he,?_⟩
    rwa [mul_assoc,inv_mul_cancel_right]
  · rintro ⟨a,ha,hh⟩
    refine ⟨a*(g*h⁻¹)⁻¹,z.D.mul_mem ha (z.D.inv_mem he),?_⟩
    rwa [mul_assoc,mul_inv_rev,inv_inv,inv_mul_cancel_right]

theorem hits_shift (g k : T.S) :
    z.hits v g ↔ z.hits (N.action.act k.val v) (g*k) := by
  rw [hits,hits,T.outer.act_mul,Subgroup.coe_mul,C.route_mul,C.child.action.act_mul]
  change _ ↔ _ = C.row _ (C.outer.act (C.outer.act z.i g.val) k.val)
  rw [C.row_act,(C.child.action.bijective _).injective.eq_iff]
  rfl

theorem necessary (g k : T.S) (hk : N.action.act k.val v = T.target) :
    z.marked v g ↔ z.marked T.target (g*k) := by
  rw [← hk,marked,marked]
  exact exists_congr fun a => and_congr_right' (by rw [← mul_assoc]; exact z.hits_shift _ _)

theorem one : z.marked v 1 := by
  refine ⟨1,z.D.one_mem,?_⟩
  rw [one_mul,hits,Subgroup.coe_one,C.route_one,C.child.action.act_one,T.outer.act_one]

theorem stab_hit (g : z.L) : z.hits v g.val ↔ g ∈ z.scalar.left.ker := by
  rw [hits,show T.outer.act z.i g.val = z.i from g.property,MonoidHom.mem_ker,z.kernel]
  rfl

theorem marked_stab (g : z.L) :
    z.marked v g.val ↔ g ∈ listGroup z.digit.gens := by
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,hm⟩
    exact (Subgroup.mul_mem_cancel_left _ hb).mp (z.digit.lower ((z.stab_hit (b*g)).mp hm))
  · intro hg
    exact (z.same v g.val 1 (by rw [inv_one,mul_one]; exact ⟨_,hg,rfl⟩)).mpr z.one

theorem proper : ¬ ∀ g : T.S, z.marked v g := by
  intro h
  have ht : listGroup z.digit.gens = ⊤ :=
    top_unique fun g _ => (z.marked_stab g).mp (h g.val)
  have he := z.digit.proper ht
  obtain ⟨a,ha,hm⟩ := h z.g
  let b : z.L := ⟨a,z.below ha⟩
  have hx := (z.stab_hit b).mpr (he.ge (Subgroup.mem_top _))
  have hb : T.outer.act z.i a = z.i := z.below ha
  change z.hits v a at hx
  rw [hits,hb] at hx
  rw [hits,T.outer.act_mul,hb,Subgroup.coe_mul,C.route_mul,C.child.action.act_mul,hx,
    show C.outer.act z.i a.val = z.i from hb] at hm
  exact z.moved hm

end Problem.Violation
end Restriction
end GI.Vector.Affine.Frame
