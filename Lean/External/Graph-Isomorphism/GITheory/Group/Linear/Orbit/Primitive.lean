module

public import GITheory.Group.Linear.Orbit.Transitive

@[expose] public section

/-!
# A smallest orbit summand has primitive local action

The orbit of a vector lying in a further local summand consists of
eigenvectors, with eigenvalue zero or one, for the local projector
extended by zero. A finest orbit summand containing the vector must
therefore lie inside that smaller local summand.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A decomposition with a distinguished summand. Every operator
fixing the chosen vector and acting by zeros and ones on its orbit
must also fix the entire distinguished summand. -/
structure OrbitBlocks (H : Subgroup (V ≃ₗ[K] V)) (x : V) where
  t : ℕ
  B : Blocks H t
  index : Fin t
  mem : x ∈ B.space index
  fixed : ∀ T : V →ₗ[K] V, (∀ y ∈ orbit H x, T y = 0 ∨ T y = y) →
    T x = x → ∀ z : B.space index, T z.val = z.val

variable {H : Subgroup (V ≃ₗ[K] V)}

namespace Blocks

variable {t : ℕ} (B : Blocks H t) (i : Fin t) {s : ℕ}
    (C : Blocks (B.restrict i).range s) (j : Fin s)

noncomputable def subprojection : V →ₗ[K] V :=
  (B.space i).subtype.comp ((C.space j).subtype.comp ((C.project j).comp (B.project i)))

theorem subprojection_self (x : C.space j) :
    B.subprojection i C j x.val.val = x.val.val := by
  simp only [subprojection,LinearMap.comp_apply,B.project_self,C.project_self]
  rfl

theorem subprojection_orbit (x : C.space j) (y : V) (hy : y ∈ orbit H x.val.val) :
    B.subprojection i C j y = 0 ∨ B.subprojection i C j y = y := by
  obtain ⟨g,rfl⟩ := hy
  by_cases he : B.perm g i = i
  · let a : (B.restrict i).range := (B.restrict i).rangeRestrict ⟨g,he⟩
    by_cases ha : C.perm a j = j
    · right
      have hm := C.move a j x
      rw [ha] at hm
      exact B.subprojection_self i C j ⟨_,hm⟩
    left
    change B.subprojection i C j (a.val x.val).val = 0
    simp only [subprojection,LinearMap.comp_apply,B.project_self]
    rw [C.project_other (Ne.symm ha) ⟨_,C.move a j x⟩,map_zero,map_zero]
  left
  simp only [subprojection,LinearMap.comp_apply]
  rw [B.project_other (Ne.symm he) ⟨_,B.move g i x.val⟩,map_zero,map_zero,map_zero]

theorem finer [Finite V] (x : C.space j) (A : OrbitBlocks H x.val.val) :
    Nat.card (A.B.space A.index) ≤ Nat.card (C.space j) := by
  have h := A.fixed _ (B.subprojection_orbit i C j x) (B.subprojection_self i C j x)
  let f (z : A.B.space A.index) := C.project j (B.project i z.val)
  apply Nat.card_le_card_of_injective f
  intro y z he
  apply Subtype.ext
  rw [← h y,← h z]
  exact congrArg (fun a : C.space j => a.val.val) he

end Blocks

namespace OrbitBlocks

variable [Finite V] (A : ∀ x : {x : V // x ≠ 0}, OrbitBlocks H x.val)

theorem exists_primitive (hi : Irreducible H.subtype) :
    ∃ x, ∀ i, Primitive ((A x).B.restrict i).range := by
  have := hi.nontrivial
  have : Nonempty {x : V // x ≠ 0} := nonempty_subtype.mpr (exists_ne 0)
  obtain ⟨x,hx⟩ := Finite.exists_min (fun y => Nat.card ((A y).B.space (A y).index))
  refine ⟨x,fun i => ⟨((A x).B.irreducible i hi).range,?_⟩⟩
  intro s hs
  constructor
  intro C
  let j : Fin s := ⟨0,by omega⟩
  have := C.nontrivial j
  obtain ⟨y,hy⟩ := exists_ne (0 : C.space j)
  let z : {v : V // v ≠ 0} := ⟨y.val.val,fun he => hy (Subtype.ext (Subtype.ext he))⟩
  have h := (hx z).trans ((A x).B.finer i C j y (A z))
  rw [(A x).B.card_eq hi _ i] at h
  exact (C.smaller hs j).not_ge h

end OrbitBlocks
end GI.Linear
