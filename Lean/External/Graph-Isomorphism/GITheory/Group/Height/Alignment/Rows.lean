module

public import GITheory.Group.Height.Alignment.Transport
public import GITheory.Bound.Enlarge.Class

@[expose] public section

/-!
# Independent copies on the existing row cover

The kernel of the independent enlargement is the full product of the
original row images. The comparison uses the intrinsic row quotients,
so it requires no choices of representative permutations.
-/

namespace GI.Height.Alignment

open Function GI.Faithful.Linked Subgroup

namespace Copies

variable {G Q I X : Type} [Group G] [Group Q] [DecidableEq I] (P : Projection G Q I X)

noncomputable def patch (i : I) : P.original.Factor i ≃* (P.patch i).range := by
  let N : Subgroup P.top.ker := P.original.null i
  have : N.Normal := P.original.null_normal i
  have he : N = (P.localImage i).ker := (P.localImage_ker i).symm
  change (P.top.ker ⧸ N) ≃* _
  exact (QuotientGroup.quotientMulEquivOfEq he).trans
    ((QuotientGroup.quotientKerEquivRange (P.localImage i)).trans
      (MulEquiv.subgroupCongr (P.patch_range i)))

theorem patch_mk (i : I) (x : P.top.ker) :
    patch P i (P.original.coordinate i x) = (P.patch i).rangeRestrict (P.prior x) := rfl

noncomputable def rows : P.read.ker →* ∀ i, P.original.Factor i :=
  MonoidHom.pi fun i => (patch P i).symm.toMonoidHom.comp (P.patch i).rangeRestrict

theorem patch_rows (i : I) (y : P.read.ker) :
    patch P i (rows P y i) = (P.patch i).rangeRestrict y :=
  (patch P i).apply_symm_apply _

theorem prior (x : P.top.ker) (i : I) :
    rows P (P.prior x) i = P.original.coordinate i x :=
  (patch P i).injective ((patch_rows _ _ _).trans (patch_mk _ _ _).symm)

theorem injective : Injective (rows P) := by
  intro x y h
  apply P.tuple_injective
  funext i
  exact (patch_rows P i x).symm.trans
    ((congrArg (patch P i) (congrFun h i)).trans (patch_rows P i y))

theorem single (i : I) (x : P.original.Factor i) :
    ∃ y : P.read.ker, rows P y i = x ∧ ∀ j, i ≠ j → rows P y j = 1 := by
  obtain ⟨y,hy⟩ := (patch P i x).property
  refine ⟨P.patch i y,?_,?_⟩
  · apply (patch P i).injective
    rw [patch_rows]
    exact Subtype.ext ((P.patch_idempotent i y).trans hy)
  intro j hj
  apply (patch P j).injective
  rw [patch_rows,map_one]
  exact Subtype.ext (P.patch_other i j hj y)

private theorem partial_tuple (v : ∀ i, P.original.Factor i) (s : Finset I) :
    ∃ y : P.read.ker, (∀ i ∈ s, rows P y i = v i) ∧ ∀ i ∉ s, rows P y i = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert i s h ih =>
    obtain ⟨x,hx,hx'⟩ := single P i (v i)
    obtain ⟨y,hy,hy'⟩ := ih
    refine ⟨x*y,?_,?_⟩
    · intro j hj
      rw [map_mul,Pi.mul_apply]
      by_cases he : i = j
      · subst j
        rw [hx,hy' i h,mul_one]
      rw [hx' j he,hy j ((Finset.mem_insert.mp hj).resolve_left (Ne.symm he)),one_mul]
    intro j hj
    rw [Finset.mem_insert,not_or] at hj
    rw [map_mul,Pi.mul_apply,hx' j (Ne.symm hj.1),hy' j hj.2,one_mul]

theorem surjective [Finite I] : Surjective (rows P) := by
  let := Fintype.ofFinite I
  intro v
  obtain ⟨y,hy,_⟩ := partial_tuple P v Finset.univ
  exact ⟨y,funext fun i => hy i (Finset.mem_univ i)⟩

noncomputable def equiv [Finite I] : P.read.ker ≃* ∀ i, P.original.Factor i :=
  MulEquiv.ofBijective _ ⟨injective P,surjective P⟩

end Copies

end GI.Height.Alignment
