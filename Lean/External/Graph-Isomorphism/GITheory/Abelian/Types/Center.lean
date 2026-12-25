module

public import GITheory.Abelian.Types.Action

@[expose] public section

/-!
# Computing the labels via the commutant center

The primitive central idempotents of the commutant correspond one-to-one
to the primitive idempotents of its center. Normality preserves that center.
This reduces listing all labels to the existing commutative splitting routine.
-/

namespace GI.Abelian.Types

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {H : Subgroup G} {U W : Submodule F V}

variable (ρ H)

def center :=
  ρ.intertwiners H ⊓ Subalgebra.centralizer F (ρ.intertwiners H : Set (End F V))

theorem mem_center (T : End F V) :
    T ∈ center ρ H ↔ T ∈ ρ.intertwiners H ∧ ∀ W ∈ ρ.intertwiners H, W*T = T*W :=
  and_congr_right fun _ => Subalgebra.mem_centralizer_iff _

instance center_commutative : IsMulCommutative (center ρ H) := by
  apply isMulCommutative_iff.mpr
  intro x y
  exact Subtype.ext (((mem_center ρ H _).mp y.property).2 x.val x.property.1)

theorem center_normalized [H.Normal] : ρ.Normalizes (center ρ H) := by
  intro g T ht
  obtain ⟨hm,hc⟩ := (mem_center ρ H _).mp ht
  refine (mem_center ρ H _).mpr ⟨normalized ρ H g _ hm,?_⟩
  intro W hw
  have he := congrArg (ρ.onEnd.act g) (hc _ (normalized ρ H g⁻¹ W hw))
  have hmul (a b : End F V) : ρ.onEnd.act g (a*b) = ρ.onEnd.act g a * ρ.onEnd.act g b :=
    map_mul (LinearEquiv.conjAlgEquiv F (ρ.equiv g)) a b
  rwa [hmul,hmul,show ρ.onEnd.act g (ρ.onEnd.act g⁻¹ W) = W from
    ρ.onEnd.vectors.inv_act _ _] at he

variable {ρ H}

def forget (b : center ρ H) : ρ.intertwiners H := ⟨b.val,b.property.1⟩

theorem forget_injective : Function.Injective (forget (ρ := ρ) (H := H)) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : ρ.intertwiners H => x.val) h)

theorem forget_commutes (b : center ρ H) (x : ρ.intertwiners H) :
    forget b * x = x * forget b :=
  Subtype.ext (((mem_center _ _ _).mp b.property).2 x.val x.property).symm

def remember (b : ρ.intertwiners H) (h : ∀ x, b*x = x*b) : center ρ H :=
  ⟨b.val,(mem_center _ _ _).mpr
    ⟨b.property,fun x hx => congrArg Subtype.val (h ⟨x,hx⟩).symm⟩⟩

def ofCenter (b : Label (center ρ H)) : Index ρ H := by
  refine ⟨forget b.val,congrArg forget b.property.1.eq,
    forget_commutes _,fun h => b.property.2.2.1 (forget_injective h),?_⟩
  intro x hi hc he
  have h := b.property.2.2.2 (remember x hc) (forget_injective hi.eq)
    (fun y => forget_injective (hc (forget y))) (forget_injective he)
  exact h.imp (congrArg forget) (congrArg forget)

def toCenter (a : Index ρ H) : Label (center ρ H) := by
  let b := remember a.val a.property.2.1
  refine ⟨b,forget_injective a.property.1.eq,fun y => forget_injective (a.property.2.1 (forget y)),
    fun h => a.property.2.2.1 (congrArg forget h),?_⟩
  intro y hi _ he
  have h := a.property.2.2.2 (forget y) (congrArg forget hi.eq)
    (forget_commutes y) (congrArg forget he)
  exact h.imp (fun hz => forget_injective hz) (fun heq => forget_injective heq)

def centerEquiv (ρ : LinearRight F G V) (H : Subgroup G) :
    Label (center ρ H) ≃ Index ρ H where
  toFun := ofCenter
  invFun := toCenter
  left_inv _ := rfl
  right_inv _ := rfl

end GI.Abelian.Types
