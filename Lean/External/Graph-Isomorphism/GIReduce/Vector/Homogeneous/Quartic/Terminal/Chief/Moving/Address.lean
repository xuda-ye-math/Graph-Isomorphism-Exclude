module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Rows

@[expose] public section

/-!
# Identifying moved kernels in the faithful group

One inclusion test suffices because the simple quotients have maximal
proper kernels. The equality of two active addresses is just equality
of the chief-layer numbers and the two numbers within that layer.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose.Effective.Listing

variable {R : Type} {xs : List R} (h : Listing xs)

def rank : R ≃ Fin xs.length :=
  (Equiv.ofBijective xs.get
    ⟨fun _ _ eq => h.nodup.get_inj_iff.mp eq,fun x => List.mem_iff_get.mp (h.full x)⟩).symm

theorem get_rank (x : R) : xs.get (h.rank x) = x := h.rank.symm_apply_apply x

theorem rank_get (i : Fin xs.length) : h.rank (xs.get i) = i := h.rank.apply_symm_apply i

end GI.Vector.Coordinates.Decompose.Effective.Listing

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

abbrev activeRank : C.activeSlots ≃ Fin C.activeRows.length := C.activeRows_spec.rank

theorem activeKey_eq (x y : C.ActiveKey) :
    x.1.val.val = y.1.val.val ∧ x.2.val = y.2.val ↔ x = y := by
  refine ⟨?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  rcases x with ⟨j,k⟩
  rcases y with ⟨l,m⟩
  rintro ⟨h1,h2⟩
  have h : j = l := Subtype.ext (Fin.ext h1)
  subst l
  exact congrArg (Sigma.mk j) (Fin.ext h2)

variable (j : C.ActivePerfect) (g : N.G) (k l : (C.activeMaps j).Index)

theorem activeNext_le :
    listGroup ((C.activeDenominator j k).map fun z => g * z * g⁻¹) ≤
      listGroup (C.activeDenominator j l) ↔ l = C.activeNext j g k := by
  have eq : ((C.activeDenominator j k).map fun z => g * z * g⁻¹) =
      ((C.activeRoots j k).map (MulAut.conjNormal g)).map (C.upper j.val).group.subtype := by
    rw [activeDenominator,List.map_map,List.map_map]
    rfl
  erw [eq,listGroup_map,C.activeRoots_conj,C.activeDenominator_eq,
    Subgroup.map_le_map_iff_of_injective (C.upper j.val).group.subtype_injective,
    Simple.kernel_le_iff_eq _ ((C.activeMaps j).onto _) _ ((C.activeMaps j).onto l)]
  exact (C.activeMaps j).injective.eq_iff.trans eq_comm

theorem activeNext_test_image {H : Type} [Group H] (u : N.G →* H) (hu : Function.Injective u) :
    listGroup (((C.activeDenominator j k).map u).map fun z => u g * z * (u g)⁻¹) ≤
      listGroup ((C.activeDenominator j l).map u) ↔ l = C.activeNext j g k := by
  have eq : (((C.activeDenominator j k).map u).map fun z => u g * z * (u g)⁻¹) =
      ((C.activeDenominator j k).map fun z => g * z * g⁻¹).map u := by
    simp only [List.map_map,Function.comp_def,map_mul,map_inv]
  rw [eq,listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective hu,C.activeNext_le]

end GI.Vector.Affine.Frame.Chief

