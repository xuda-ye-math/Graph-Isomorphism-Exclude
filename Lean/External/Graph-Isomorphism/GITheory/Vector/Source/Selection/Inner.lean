module

public import GITheory.Vector.Source.Selection.Series
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# The normal inner product in the selected image

At each selected step the testing subgroup and the lower endpoint
generate the upper endpoint by chiefness. Its image in the simultaneous
action gives an arbitrary inner automorphism supported at this one step.
-/

namespace GI.Vector.Source.Selection.Series

open Subgroup

variable {G I : Type} [Group G] [LinearOrder I]
    (C : Series G I) {A S : Finset I}

theorem detects (h : C.Greedy A S) (i : I) (hi : i ∈ A) :
    C.upper i ⊓ (C.joint S).ker ≤ C.lower i := by
  intro g hg
  have he := (C.joint_ker S g).mp hg.2
  by_cases hs : i ∈ S
  · exact C.action_ker i ⟨hg.1,he i hs⟩
  have hk : C.upper i ⊓ (C.joint (S.filter (· < i))).ker ≤ C.lower i :=
    not_not.mp (mt (h.2 i hi).mpr hs)
  exact hk ⟨hg.1,(C.joint_ker _ g).mpr fun j hj => he j (Finset.mem_filter.mp hj).1⟩

theorem realize (h : C.Greedy A S) (i : S) (t : C.M i) :
    Pi.mulSingle (M := fun j : S => MulAut (C.M j)) i (MulAut.conj t) ∈ (C.joint S).range := by
  let K := C.upper i ⊓ (C.joint (S.filter (· < i.val))).ker
  have hg : K ⊔ C.lower i = C.upper i := by
    apply ((C.chief i).gap _ inferInstance le_sup_right
      (sup_le inf_le_left (C.chief i).strict.le)).resolve_left
    intro he
    exact (h.2 i (h.1 i.property)).mp i.property (le_sup_left.trans he.le)
  obtain ⟨x,hx⟩ := C.onto i t
  obtain ⟨g,hg,k,hk,hx'⟩ := mem_sup_of_normal_right.mp
    (show x.val ∈ K ⊔ C.lower i from hg.symm ▸ x.property)
  refine ⟨g,?_⟩
  funext j
  change C.action j g = _
  by_cases he : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,← hx,← C.action_inner,← hx',map_mul,
      MonoidHom.mem_ker.mp (C.action_lower _ hk),mul_one]
  rw [Pi.mulSingle_eq_of_ne he]
  rcases lt_or_gt_of_ne (show j.val ≠ i.val from mt Subtype.ext he) with hj | hj
  · exact (C.joint_ker _ g).mp hg.2 _ (Finset.mem_filter.mpr ⟨j.property,hj⟩)
  · exact C.action_lower j (C.before i j hj hg.1)

def inners (S : Finset I) : (∀ i : S, C.M i) →* ∀ i : S, MulAut (C.M i) where
  toFun t := fun i => MulAut.conj (t i)
  map_one' := funext fun _ => map_one _
  map_mul' := fun _ _ => funext fun _ => map_mul _ _ _

theorem inners_injective (S : Finset I) : Function.Injective (C.inners S) :=
  fun _ _ h => funext fun i => C.inner_injective i (congrFun h i)

theorem mem_inners (p : ∀ i : S, MulAut (C.M i)) :
    p ∈ (C.inners S).range ↔ ∀ i : S, p i ∈ Simple.inner (C.M i) := by
  constructor
  · rintro ⟨t,rfl⟩ i
    exact ⟨t i,rfl⟩
  intro h
  have hx (i : S) : ∃ t, MulAut.conj t = p i := h i
  choose t ht using hx
  exact ⟨t,funext ht⟩

instance inners_normal (S : Finset I) : (C.inners S).range.Normal where
  conj_mem x hx g := (C.mem_inners _).mpr fun i =>
    (Simple.inner_normal (C.M i)).conj_mem _ ((C.mem_inners x).mp hx i) (g i)

theorem inners_le (h : C.Greedy A S) : (C.inners S).range ≤ (C.joint S).range := by
  rintro p ⟨t,rfl⟩
  apply Subgroup.pi_mem_of_mulSingle_mem
  exact fun i => C.realize h i (t i)

abbrev P (S : Finset I) := (C.joint S).range

abbrev D (S : Finset I) : Subgroup (C.P S) :=
  (C.inners S).range.subgroupOf (C.P S)

theorem normal (S : Finset I) : (C.D S).Normal := inferInstance

noncomputable def productEquiv (h : C.Greedy A S) : C.D S ≃* ∀ i : S, C.M i :=
  (Subgroup.subgroupOfEquivOfLe (C.inners_le h)).trans
    (MonoidHom.ofInjective (C.inners_injective S)).symm

end GI.Vector.Source.Selection.Series
