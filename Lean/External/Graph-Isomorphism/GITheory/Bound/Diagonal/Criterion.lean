module

public import GITheory.Bound.Diagonal.Projection

@[expose] public section

/-!
# An intrinsic characterization of the finite independence check

The test succeeds precisely when every coordinate group is covered
by elements supported on its kernel class. This characterization is
independent of the numbering used for the classes.
-/

namespace GI.Faithful.Linked.System

variable {G Q I X : Type*} [Group G] [Group Q] (S : System G Q I X)

def FullClasses : Prop := ∀ i, (S.supports i).map (S.coordinate i) = ⊤

theorem full_iff : S.FullClasses ↔
    ∀ i (g : G), S.top g = 1 → ∃ h, S.top h = 1 ∧ g*h⁻¹ ∈ S.rowKernel i ∧
      ∀ j, S.rowKernel j ≠ S.rowKernel i → h ∈ S.rowKernel j := by
  constructor
  · intro H i g hg
    let x : S.top.ker := ⟨g,hg⟩
    have hy : S.coordinate i x ∈ (S.supports i).map (S.coordinate i) :=
      (H i).ge (Subgroup.mem_top _)
    obtain ⟨y,hs,he⟩ := hy
    have hh : x*y⁻¹ ∈ S.null i := by
      rw [← S.coordinate_ker,MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    exact ⟨y.val,y.property,hh,(S.supports_iff _ _).mp hs⟩
  intro H i
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S.null i) x
  obtain ⟨h,ht,hi,hj⟩ := H i g.val g.property
  let y : S.top.ker := ⟨h,ht⟩
  refine ⟨y,(S.supports_iff _ _).mpr hj,?_⟩
  have he : g*y⁻¹ ∈ S.null i := hi
  rw [← S.coordinate_ker,MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at he
  exact he.symm

variable [Fintype I] [LinearOrder I] (R : I → I → Bool)
    (h : S.Detects R) (hs : Function.Surjective S.top)

theorem canonical_independent :
    (S.canonical R h hs).grouped.Independent ↔ S.FullClasses := by
  let A := S.canonical R h hs
  have he (i j : I) : A.label i = A.label j ↔ S.rowKernel i = S.rowKernel j :=
    S.first_iff R h i j
  rw [S.full_iff]
  constructor
  · intro hp i g hg
    obtain ⟨y,hy,hi,hj⟩ := A.split hp (A.label i) g hg
    rw [A.same_kernel] at hi
    refine ⟨y,hy,hi,?_⟩
    intro j hne
    rw [← A.same_kernel]
    exact hj _ (mt (he j i).mp hne)
  intro hp p g hg
  by_cases h₀ : ∃ i, A.label i = p
  · obtain ⟨i,rfl⟩ := h₀
    obtain ⟨y,hy,hi,hj⟩ := hp i g hg
    refine ⟨y,⟨hy,?_⟩,?_⟩
    · rintro x ⟨_,hne,j,rfl,hx⟩
      exact (hj j (mt (he j i).mpr hne)).2 x hx
    rintro x ⟨j,hj,hx⟩
    have ht := (show g*y⁻¹ ∈ S.rowKernel j from ((he j i).mp hj).ge hi).2 x hx
    rw [S.points.act_mul] at ht
    change S.points.act x g = S.points.act x y
    simpa only [S.points.inv_act] using congrArg (fun z => S.points.act z y) ht
  refine ⟨1,(A.grouped.supported p).one_mem,?_⟩
  rintro _ ⟨j,hj,_⟩
  exact (h₀ ⟨j,hj⟩).elim

end GI.Faithful.Linked.System
