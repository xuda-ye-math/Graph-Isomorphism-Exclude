module

public import GIReduce.Vector.Affine.Principal.Restriction

@[expose] public section

/-!
# Coefficients for the fourth tensor power

On a positive-dimensional simple frame these are the full commutant.
The prime field gives a total definition on other frames when the
commutant is not a field. Every operator is linear over the chosen field.
-/

noncomputable section

namespace GI.Vector.Affine.Frame

open Module GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]

structure PowerBase (N : Frame.{0,0} p P d) where
  K : Type
  [field : Field K]
  [finite : Finite K]
  [algebra : Algebra (ZMod p) K]
  [module : Module K N.V]
  [tower : IsScalarTower (ZMod p) K N.V]
  commute : ∀ (a : N.action.operators) (c : K) (x : N.V), a.val (c • x) = c • a.val x

attribute [instance] PowerBase.field PowerBase.finite PowerBase.algebra PowerBase.module
    PowerBase.tower

variable (N : Frame.{0,0} p P d)

def primeBase : N.PowerBase where
  K := ZMod p
  commute a c x := map_smul a.val c x

def centralBase (he : IsField (N.action.intertwiners ⊤)) : N.PowerBase := by
  let _ := he.toField
  have : Finite (End (ZMod p) N.V) := Finite.of_injective
    (fun T : End (ZMod p) N.V => (T : N.V → N.V)) LinearMap.coe_injective
  refine { K := N.action.intertwiners ⊤, commute := ?_ }
  intro a c x
  have hc : c.val ∈ N.action.commutant N.opBasis := by
    rw [N.action.commutant_eq]
    exact c.property
  exact LinearMap.congr_fun (N.action.commutant_commutes N.opBasis ⟨_,hc⟩ a) x

open scoped Classical in
def powerBase : N.PowerBase :=
  if he : IsField (N.action.intertwiners ⊤) then N.centralBase he else N.primeBase

theorem powerBase_eq (he : IsField (N.action.intertwiners ⊤)) :
    N.powerBase = N.centralBase he := by
  rw [powerBase,dite_eq_left he]

theorem powerBase_simple (hs : N.action.Simple) (hn : 0 < N.dimension) :
    N.powerBase = N.centralBase (N.commutant_field hs hn) :=
  N.powerBase_eq _

namespace PowerBase

variable {N} (B : N.PowerBase)

def representation : LinearRight B.K N.G N.V where
  act g := {
    toFun := N.action.act g
    map_add' := map_add _
    map_smul' := B.commute ⟨_,N.action.act_mem g⟩ }
  act_one := N.action.act_one
  act_mul := N.action.act_mul

theorem act (g : N.G) (x : N.V) : B.representation.act g x = N.action.act g x := rfl

theorem dim_mul : finrank (ZMod p) B.K * finrank B.K N.V = N.dimension := by
  rw [finrank_mul_finrank,N.dimension_eq]

theorem dim_le : finrank B.K N.V ≤ N.dimension := by
  rw [← B.dim_mul]
  exact Nat.le_mul_of_pos_left _ finrank_pos

end PowerBase

theorem powerBase_dimension (he : IsField (N.action.intertwiners ⊤)) :
    finrank N.powerBase.K N.V = N.action.weight := by
  rw [N.powerBase_eq he,LinearRight.weight,← N.dimension_eq,← (N.centralBase he).dim_mul]
  exact (Nat.mul_div_cancel_left _ (show 0 < finrank (ZMod p) (N.centralBase he).K from
    finrank_pos)).symm

end GI.Vector.Affine.Frame
