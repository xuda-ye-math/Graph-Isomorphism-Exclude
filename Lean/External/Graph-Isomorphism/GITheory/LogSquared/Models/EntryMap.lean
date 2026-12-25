module

public import GITheory.LogSquared.Models.Locate

@[expose] public section

/-!
# Extending a change of field through matrix equations and closure
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

theorem carry_closure {G H : Type} [Group G] [Group H] (f : G ≃* H)
    (P : G → Prop) (Q : H → Prop) (he : ∀ g, P g ↔ Q (f g)) :
    (Subgroup.closure {g | P g}).map f.toMonoidHom = Subgroup.closure {g | Q g} := by
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (he x).mp hx
  · intro hy
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,(he x).mpr hy,rfl⟩

theorem matrix_change (e : F ≃+* K) (P : Matrix I I F → Prop) (Q : Matrix I I K → Prop)
    (h : ∀ A, P A ↔ Q (A.map e)) :
    (Subgroup.closure {g : GL I F | P g.val}).map (GeneralLinearGroup.mapEquiv I e).toMonoidHom =
      Subgroup.closure {g : GL I K | Q g.val} :=
  carry_closure (GeneralLinearGroup.mapEquiv I e) (fun g => P g.val) (fun g => Q g.val)
    fun g => h g.val

theorem equivalent {G H : Type} [Group G] [Group H] (f : G ≃* H)
    {A : Subgroup G} {B : Subgroup H} (h : A.map f.toMonoidHom = B) :
    Nonempty (A ≃* B) :=
  ⟨(f.subgroupMap A).trans (MulEquiv.subgroupCongr h)⟩

theorem entry_eq (e : F ≃+* K) (A B : Matrix I I F) :
    A = B ↔ A.map e = B.map e := e.mapMatrix.injective.eq_iff.symm

omit [DecidableEq I] in
theorem entry_vector (e : F ≃+* K) (A : Matrix I I F) (x : I → F) :
    e ∘ (A *ᵥ x) = (A.map e) *ᵥ (e ∘ x) :=
  funext (e.toRingHom.map_mulVec A x)

end GI.LogSquared.Models

