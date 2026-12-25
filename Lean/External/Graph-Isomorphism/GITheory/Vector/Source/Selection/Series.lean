module

public import GITheory.Group.Services.Chief
public import GITheory.Group.Semisimple.Outer

@[expose] public section

/-!
# Greedy selection on an arbitrary list of active chief layers

The ambient group need not act faithfully. Each listed layer comes with
the actual equivalence of its chief section with a simple power. The
intervening inactive layers may have been discarded.
-/

namespace GI.Vector.Source.Selection

open Subgroup

structure Series (G I : Type) [Group G] [LinearOrder I] where
  lower : I → Subgroup G
  upper : I → Subgroup G
  [lowerNormal : ∀ i, (lower i).Normal]
  [upperNormal : ∀ i, (upper i).Normal]
  chief : ∀ i, ChiefStep (lower i) (upper i)
  before : ∀ i j, i < j → upper i ≤ lower j
  T : I → Type
  [group : ∀ i, Group (T i)]
  [finite : ∀ i, Finite (T i)]
  [simple : ∀ i, IsSimpleGroup (T i)]
  [perfect : ∀ i, Group.IsPerfect (T i)]
  r : I → ℕ
  model : ∀ i, ChiefStep.sectionGroup (lower i) (upper i) ≃* (Fin (r i) → T i)

attribute [instance] Series.lowerNormal Series.upperNormal Series.group Series.finite
  Series.simple Series.perfect

namespace Series

variable {G I : Type} [Group G] [LinearOrder I] (C : Series G I)

abbrev M (i : I) := Fin (C.r i) → C.T i

local instance normal_section (i : I) :
    (ChiefStep.sectionGroup (C.lower i) (C.upper i)).Normal :=
  ChiefStep.section_normal

def project (i : I) : C.upper i →* C.M i :=
  (C.model i).toMonoidHom.comp ((QuotientGroup.mk' (C.lower i)).subgroupMap (C.upper i))

theorem onto (i : I) : Function.Surjective (C.project i) :=
  (C.model i).surjective.comp ((QuotientGroup.mk' (C.lower i)).subgroupMap_surjective _)

theorem project_ker (i : I) (x : C.upper i) : C.project i x = 1 ↔ x.val ∈ C.lower i := by
  rw [project,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.map_eq_one_iff,
    Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff x.val

def action (i : I) : G →* MulAut (C.M i) :=
  (Simple.conjugation (C.model i)).comp (QuotientGroup.mk' (C.lower i))

theorem action_inner (i : I) (x : C.upper i) :
    C.action i x.val = MulAut.conj (C.project i x) :=
  Simple.conjugation_inner (C.model i) ((QuotientGroup.mk' (C.lower i)).subgroupMap _ x)

theorem action_lower (i : I) : C.lower i ≤ (C.action i).ker := by
  intro x hx
  rw [action,MonoidHom.mem_ker,MonoidHom.comp_apply,
    show QuotientGroup.mk' (C.lower i) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx,map_one]

theorem inner_injective (i : I) : Function.Injective (MulAut.conj (G := C.M i)) := by
  intro x y h
  funext j
  apply Simple.conj_injective
  exact MulEquiv.ext fun a => congrArg (fun e : MulAut (C.M i) => e (fun _ => a) j) h

theorem action_ker (i : I) : C.upper i ⊓ (C.action i).ker ≤ C.lower i := by
  intro x hx
  let y : C.upper i := ⟨x,hx.1⟩
  apply (C.project_ker i y).mp
  apply C.inner_injective i
  rw [← C.action_inner,map_one]
  exact hx.2

def joint (S : Finset I) : G →* ∀ i : S, MulAut (C.M i) :=
  MonoidHom.pi fun i => C.action i

theorem joint_ker (S : Finset I) (g : G) :
    g ∈ (C.joint S).ker ↔ ∀ i ∈ S, C.action i g = 1 := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩

def test (S : Finset I) (i : I) : Prop :=
  ¬ C.upper i ⊓ (C.joint (S.filter (· < i))).ker ≤ C.lower i

def Greedy (A S : Finset I) : Prop :=
  S ⊆ A ∧ ∀ i ∈ A, i ∈ S ↔ C.test S i

theorem test_insert {i j : I} (h : j ≤ i) (S : Finset I) :
    C.test (insert i S) j ↔ C.test S j := by
  have he : (insert i S).filter (· < j) = S.filter (· < j) := by
    ext k
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]
    exact ⟨fun h' => ⟨h'.1.resolve_left (h'.2.trans_le h).ne,h'.2⟩,
      fun h' => ⟨Or.inr h'.1,h'.2⟩⟩
  rw [test,he,test]

theorem exists_greedy (A : Finset I) : ∃ S, C.Greedy A S := by
  induction A using Finset.induction_on_max with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp⟩
  | insert i A hi ih =>
    obtain ⟨S,hS,he⟩ := ih
    by_cases h : C.test S i
    · refine ⟨insert i S,Finset.insert_subset_insert _ hS,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [C.test_insert le_rfl]
        exact iff_of_true (Finset.mem_insert_self _ _) h
      rw [C.test_insert (hi j hj).le,Finset.mem_insert,or_iff_right (hi j hj).ne]
      exact he j hj
    · refine ⟨S,Finset.Subset.trans hS (Finset.subset_insert _ _),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact iff_of_false (fun hs => (hi j (hS hs)).false) h
      exact he j hj

end Series
end GI.Vector.Source.Selection
