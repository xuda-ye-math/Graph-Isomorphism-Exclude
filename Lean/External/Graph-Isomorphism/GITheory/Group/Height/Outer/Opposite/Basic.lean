module

public import GITheory.Group.Simple.Outer
public import GITheory.Group.Composition
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Ordered pairs of subgroups and their common normalizer

If inner corrections can put every automorphism in the pair stabilizer,
then the stabilizer maps onto the outer group. It acts on each member
of the pair and on the common normalizer of the two subgroups.
-/

namespace GI.Height.OuterBudget.Opposite

open GI.Simple Subgroup
open scoped Pointwise

variable {G : Type*} [Group G] (U V : Subgroup G)

def turn (g : G) : Subgroup G := U.map (MulAut.conj g).toMonoidHom

def pair : Subgroup (MulAut G) :=
  MulAction.stabilizer (MulAut G) U ⊓ MulAction.stabilizer (MulAut G) V

def common : Subgroup G := normalizer U ⊓ normalizer V

theorem mem_pair (a : MulAut G) : a ∈ pair U V ↔
    U.map a.toMonoidHom = U ∧ V.map a.toMonoidHom = V := Iff.rfl

theorem turn_mul (g h : G) : turn U (g*h) = turn (turn U h) g := by
  change MulAut.conj (g*h) • U = MulAut.conj g • MulAut.conj h • U
  rw [map_mul,mul_smul]

theorem turn_one : turn U 1 = U := by
  change MulAut.conj (1 : G) • U = U
  rw [map_one,one_smul]

theorem turn_map (a : MulAut G) (g : G) :
    (turn U g).map a.toMonoidHom = turn (U.map a.toMonoidHom) (a g) := by
  have e : a * MulAut.conj g = MulAut.conj (a g) * a := by
    ext x
    simp only [MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv]
  change a • MulAut.conj g • U = MulAut.conj (a g) • a • U
  rw [← mul_smul,e,mul_smul]

def project : pair U V →* Outer G :=
  (QuotientGroup.mk' (inner G)).comp (pair U V).subtype

variable {U V}

theorem project_onto (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V) :
    Function.Surjective (project U V) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inner G) x
  obtain ⟨t,ht⟩ := norm a
  let q := QuotientGroup.mk' (inner G)
  have h : q (MulAut.conj t) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨t,rfl⟩
  refine ⟨⟨_,ht⟩,?_⟩
  change q (MulAut.conj t * a) = q a
  rw [map_mul,h,one_mul]

theorem derived {d : ℕ} (norm : ∀ a : MulAut G, ∃ t : G, MulAut.conj t * a ∈ pair U V)
    (hd : Subgroup.derivedSeries (pair U V) d = ⊥) : Subgroup.derivedSeries (Outer G) d = ⊥ := by
  rw [← Subgroup.map_derivedSeries_eq (project_onto norm),hd,Subgroup.map_bot]

theorem preserves_common (a : pair U V) : (common U V).map a.val.toMonoidHom = common U V := by
  obtain ⟨hu,hv⟩ := (mem_pair U V a.val).mp a.property
  rw [common,Subgroup.map_inf _ _ _ a.val.injective,map_equiv_normalizer_eq,
    map_equiv_normalizer_eq,hu,hv]

variable (A : Subgroup (MulAut G)) (H : Subgroup G)
    (stable : ∀ a : A, H.map a.val.toMonoidHom = H)

def restrict : A →* MulAut H where
  toFun a := (a.val.subgroupMap H).trans (MulEquiv.subgroupCongr (stable a))
  map_one' := MulEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := MulEquiv.ext fun _ => Subtype.ext rfl

theorem restrict_apply (a : A) (x : H) : (restrict A H stable a x).val = a.val x.val := rfl

theorem commutator_fixes_of_commute
    (comm : ∀ a b : A, restrict A H stable a * restrict A H stable b =
      restrict A H stable b * restrict A H stable a)
    (a : A) (ha : a ∈ _root_.commutator A) (x : G) (hx : x ∈ H) : a.val x = x := by
  have h : _root_.commutator A ≤ (restrict A H stable).ker := by
    apply Subgroup.commutator_le.mpr
    intro b _ c _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,comm]
  have he := MonoidHom.mem_ker.mp (h ha)
  exact congrArg (fun e : MulAut H => (e ⟨x,hx⟩).val) he

include stable in
theorem commutator_fixes [IsCyclic H] (a : A) (ha : a ∈ _root_.commutator A)
    (x : G) (hx : x ∈ H) : a.val x = x :=
  commutator_fixes_of_commute A H stable (fun _ _ => (IsCyclic.mulAutMulEquiv H).injective
    (by rw [map_mul,map_mul,mul_comm])) a ha x hx

theorem commutator_common [IsCyclic (common U V)] (a : pair U V)
    (ha : a ∈ _root_.commutator (pair U V)) (x : G) (hx : x ∈ common U V) : a.val x = x :=
  commutator_fixes (pair U V) (common U V) preserves_common a ha x hx

theorem commutator_right [IsCyclic V] (a : pair U V)
    (ha : a ∈ _root_.commutator (pair U V)) (x : G) (hx : x ∈ V) : a.val x = x :=
  commutator_fixes (pair U V) V (fun b => ((mem_pair U V _).mp b.property).2) a ha x hx

end GI.Height.OuterBudget.Opposite
