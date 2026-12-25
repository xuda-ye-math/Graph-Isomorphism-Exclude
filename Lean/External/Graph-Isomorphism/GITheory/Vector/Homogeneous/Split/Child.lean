module

public import GITheory.Vector.Homogeneous.Split.Joint

@[expose] public section

/-!
# A faithful simple model of the child kernel

Testing the action on constant vectors detects the kernel on every
copy at once. The simple action therefore descends faithfully to the
joint image and its copies give the complete child module.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split

open GI.FiniteAlgebra GI.Abelian Module

variable {F G V I : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K : Subgroup G}

namespace Model

variable (D : Model ρ K) (S : System ρ K I) {Q : Type} [Group Q] (p : Types.Projection K Q) (i : I)

def simpleAction : S.Ki i →* (D.piece S i ≃ₗ[F] D.piece S i) :=
  ((D.restriction S).blockAction i).left

theorem simpleAction_inv (k : S.Ki i) (x : D.piece S i) :
    (D.simpleAction S i k⁻¹ x).val = D.σ k.val⁻¹ x.val := by
  let h : (D.restriction S).τ.stabilizer i := k
  change (((D.restriction S).blockAction i).left h⁻¹ x).val = _
  rw [LinearRight.left_apply,inv_inv]
  rfl

theorem copies_act (k : S.Ki i) (x : Fin D.l → D.piece S i) :
    D.equivalence S i (fun j => D.simpleAction S i k⁻¹ (x j)) =
      (S.localLinear p i).act (S.kernelMap p i k).val (D.equivalence S i x) := by
  apply Subtype.ext
  rw [S.localLinear_kernel,D.equivalence_val,D.equivalence_val]
  simp only [D.simpleAction_inv]
  exact D.equivariant k.val (fun j => (x j).val)

theorem kernel_eq : (S.kernelMap p i).ker = (D.simpleAction S i).ker := by
  ext k
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,S.kernel_one]
  constructor
  · intro h
    apply inv_eq_one.mp
    rw [← map_inv]
    apply LinearEquiv.ext
    intro x
    exact congrFun ((D.equivalence S i).injective
      ((D.copies_act S p i k (fun _ => x)).trans (h _))) ⟨0,D.pos⟩
  intro h y
  obtain ⟨x,rfl⟩ := (D.equivalence S i).surjective y
  rw [← D.copies_act,map_inv,h,inv_one]
  rfl

theorem kernel_model :
    ∃ t : S.J p i →* (D.piece S i ≃ₗ[F] D.piece S i),
      Function.Injective t ∧ ∀ k, t (S.kernelMap p i k) = D.simpleAction S i k := by
  have he := D.kernel_eq S p i
  obtain ⟨t,ht⟩ := GI.Simple.descend _ (S.kernelMap_onto p i) (D.simpleAction S i) he.le
  refine ⟨t,?_,ht⟩
  apply t.ker_eq_bot_iff.mp
  apply bot_unique
  intro x hx
  obtain ⟨g,rfl⟩ := S.kernelMap_onto p i x
  have hg : g ∈ (D.simpleAction S i).ker := (ht g).symm.trans (MonoidHom.mem_ker.mp hx)
  exact MonoidHom.mem_ker.mp (he.ge hg)

def representation := (D.kernel_model S p i).choose

theorem faithful : Function.Injective (D.representation S p i) :=
  (D.kernel_model S p i).choose_spec.1

theorem apply_kernelMap (k : S.Ki i) :
    D.representation S p i (S.kernelMap p i k) = D.simpleAction S i k :=
  (D.kernel_model S p i).choose_spec.2 k

theorem simple_representation : GI.Linear.Irreducible (D.representation S p i) := by
  refine ⟨(D.irreducible S i).nontrivial,fun W hw => (D.irreducible S i).invariant W ?_⟩
  intro k x hx
  change D.simpleAction S i k x ∈ W
  rw [← D.apply_kernelMap S p i k]
  exact hw _ _ hx

def child : Model (S.localLinear p i) (S.J p i) where
  U := D.piece S i
  σ := D.representation S p i
  simple := D.simple_representation S p i
  l := D.l
  pos := D.pos
  e := D.equivalence S i
  equivariant u x := by
    obtain ⟨k,rfl⟩ := S.kernelMap_onto p i u
    rw [← map_inv,D.apply_kernelMap]
    exact D.copies_act S p i k x

theorem child_faithful : Function.Injective (D.child S p i).σ :=
  D.faithful S p i

end Model
end GI.Vector.Homogeneous.Split
