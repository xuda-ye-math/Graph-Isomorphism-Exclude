module

public import GITheory.Auxiliary.SingleExponential.Forest.Crown

@[expose] public section

/-!
# Aligned top classes

Equality of kernels is taken in the original group. The induced
isomorphism identifies the two alternating actions by a permutation
of their children. The class domain and total width are sums over
the actual top vertices in this equivalence class.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.Tree.Crown

open Equiv
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {T : Tree X}
  {H : Subgroup (Perm X)} (R : T.Crown H) (u : T.tops H)

def members : Finset (Finset X) :=
  (T.tops H).filter fun v => ∃ hv : v ∈ T.tops H,
    (R.project u).ker = (R.project ⟨v,hv⟩).ker

theorem member_top : R.members u ⊆ T.tops H := Finset.filter_subset _ _

theorem member (v : T.tops H) :
    v.val ∈ R.members u ↔ (R.project u).ker = (R.project v).ker := by
  exact ⟨fun h => (Finset.mem_filter.mp h).2.choose_spec,
    fun he => Finset.mem_filter.mpr ⟨v.property,v.property,he⟩⟩

theorem self : u.val ∈ R.members u := (R.member u u).mpr rfl

abbrev asTop (v : R.members u) : T.tops H := ⟨v.val,R.member_top u v.property⟩

theorem agree (v : R.members u) : (R.project u).ker = (R.project (R.asTop u v)).ker :=
  (R.member u _).mp v.property

theorem align (v : R.members u) :
    ∃ f : T.children u.val ≃ T.children v.val,
      ∀ g : H, ∀ i, regions X g.val (f i).val = (f ((R.project u g).val i)).val := by
  have hu := R.many u
  have hv := R.many (R.asTop u v)
  have := alternatingGroup.isSimpleGroup (by omega : 5 ≤ Nat.card (T.children u.val))
  have := alternatingGroup.isSimpleGroup (by omega : 5 ≤ Nat.card (T.children (R.asTop u v).val))
  obtain ⟨e,he⟩ := Simple.equiv_of_kernel_le _ (R.project_onto u) _
    (R.project_onto (R.asTop u v)) (R.agree u v).le
  have hc := Alternating.same_degree (by omega) (by omega) e
  obtain ⟨f,rfl,_⟩ := Alternating.natural (by omega) hc e
  refine ⟨f,?_⟩
  intro g i
  change ((R.project (R.asTop u v) g).val (f i)).val = (f ((R.project u g).val i)).val
  rw [← he,Equiv.altCongrHom_apply_coe,Equiv.permCongr_apply,symm_apply_apply]

def labels (v : R.members u) := (R.align u v).choose

theorem aligned (v : R.members u) (g : H) (i : T.children u.val) :
    regions X g.val (R.labels u v i).val = (R.labels u v ((R.project u g).val i)).val :=
  (R.align u v).choose_spec g i

theorem count (v : R.members u) : (T.children v.val).card = (T.children u.val).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (R.labels u v)).symm

theorem size (v : R.members u) : v.val.card = (T.children u.val).card * T.width v.val := by
  rw [← R.count u v]
  exact R.volume (R.asTop u v)

def area := (R.members u).biUnion id

def thickness := ∑ v ∈ R.members u, T.width v

theorem size_area : (R.area u).card = (T.children u.val).card * R.thickness u := by
  rw [area,Finset.card_biUnion ((T.separate H).subset (R.member_top u)).disjoint,
    thickness,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun v hv => R.size u ⟨v,hv⟩)

theorem self_le : u.val ⊆ R.area u :=
  fun _ hx => Finset.mem_biUnion.mpr ⟨_,R.self u,hx⟩

theorem le_thickness : T.width u.val ≤ R.thickness u :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (R.self u)

theorem equal_area (v : T.tops H) (he : (R.project u).ker = (R.project v).ker) :
    R.area u = R.area v := by
  have hm : R.members u = R.members v := by simp only [members,he]
  rw [area,area,hm]

theorem disjoint_area (v : T.tops H) (hne : (R.project u).ker ≠ (R.project v).ker) :
    Disjoint (R.area u) (R.area v) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,hs,hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨t,ht,hy⟩ := Finset.mem_biUnion.mp hy
  by_cases he : s = t
  · subst t
    let w : T.tops H := ⟨s,R.member_top u hs⟩
    exact hne (((R.member u w).mp hs).trans ((R.member v w).mp ht).symm)
  exact Finset.disjoint_left.mp (T.top_disjoint (R.member_top u hs) (R.member_top v ht) he) hx hy

end GI.Auxiliary.SingleExponential.Forest.Tree.Crown
