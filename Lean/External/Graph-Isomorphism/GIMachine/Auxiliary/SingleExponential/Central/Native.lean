module

public import GIMachine.Auxiliary.SingleExponential.Central.Space
public import GIMachine.Quartic.Affine.Scalars.Coordinates

@[expose] public section

/-!
# Ordered bases over a displayed finite field

A native coefficient expands in one consecutive block of prime-field
residues. The visible data are the two dimensions and field operations.
The ambient vector space may have dimension zero.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open Elimination Module ExtensionRows

structure Ground where
  p : ℕ
  [prime : Fact p.Prime]
  F : Type
  [field : Field F]
  [decF : DecidableEq F]
  [algebra : Algebra (ZMod p) F]
  k : ℕ
  e : Basis (Fin k) (ZMod p) F

namespace Ground

attribute [instance] prime field decF algebra

variable (K : Ground)

abbrev scalar (c : K.F) := row (Coordinates.fromBasis K.e).tests c

instance finite : Module.Finite (ZMod K.p) K.F := Module.Finite.of_basis K.e

theorem positive : 0 < K.k := by
  have h := Module.finrank_pos (R := ZMod K.p) (M := K.F)
  rwa [Module.finrank_eq_card_basis K.e,Fintype.card_fin] at h

end Ground

structure Native (K : Ground) where
  V : Type
  [add : AddCommGroup V]
  [space : Module K.F V]
  m : ℕ
  basis : Basis (Fin m) K.F V

namespace Native

attribute [instance] add space

variable {K : Ground} (x : Native K)

scoped instance primeSpace : Module (ZMod K.p) x.V :=
  Module.compHom x.V (algebraMap (ZMod K.p) K.F)

scoped instance towerSpace : IsScalarTower (ZMod K.p) K.F x.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev n := x.m * K.k
abbrev b := tower K.e x.basis
abbrev columns := (Coordinates.fromBasis x.b).tests
abbrev vector (v : x.V) := row x.columns v
abbrev matrix (f : x.V → x.V) := rows x.columns ((List.finRange x.n).map (fun i => f (x.b i)))
abbrev op (u : (RowEnd K.F x.V)ˣ) := x.matrix (asEquiv u)
abbrev zero (h : 0 < x.m) : Fin x.m := ⟨0,h⟩

abbrev liftSpace (h : 0 < x.m) : Space where
  p := K.p
  F := K.F
  V := x.V
  n := x.n
  positive := Nat.mul_pos h K.positive
  b := x.b

theorem vector_coord (v : x.V) (i : Fin x.m) (r : Fin K.k) :
    x.b.repr v (finProdFinEquiv (i,r)) = K.e.repr (x.basis.repr v i) r :=
  tower_repr _ _ _ _ _

theorem prime_axis (r : Fin x.n) : x.b r = K.e r.modNat • x.basis r.divNat :=
  (congrArg x.b (finProdFinEquiv.apply_symm_apply r)).symm.trans
    (tower_apply K.e x.basis r.divNat r.modNat)

theorem axis_residue (c : K.F) (i : Fin x.m) (r : Fin x.n) :
    x.b.repr (c • x.basis i) r =
      if i.val = r.divNat.val then K.e.repr c r.modNat else 0 := by
  have eq := x.vector_coord (c • x.basis i) r.divNat r.modNat
  rw [show finProdFinEquiv (r.divNat,r.modNat) = r from finProdFinEquiv.apply_symm_apply r,
    map_smul x.basis.repr,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_apply,smul_eq_mul] at eq
  simp only [eq,Fin.val_inj]
  split <;> simp

structure Visible {α : Type} (Γ : Formula.Context α) {L : α → Ground}
    (x : ∀ i, Native (L i)) : Prop where
  field : Nonunit.Visible Γ (fun i => (L i).e)
  native : Num Γ (fun i => (x i).m)

end Native

namespace Native.Visible

variable {α : Type} {Γ : Formula.Context α} {K : α → Ground}
    {x : ∀ i, Native (K i)} (h : Native.Visible Γ x)

include h

theorem prime : Num Γ (fun i => (K i).p) := h.field.prime

theorem extension : Num Γ (fun i => (K i).k) := h.field.size

theorem width : Num Γ (fun i => (x i).n) := h.native.mul h.extension

theorem liftSpace (hp : ∀ i, 0 < (x i).m) :
    Lifts.Visible Γ (fun i => (x i).liftSpace (hp i)) := ⟨h.prime,h.width⟩

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (hr : ∀ k i, Δ.val (r k) i = Γ.val k (e i)) :
    Native.Visible Δ (fun i => x (e i)) :=
  ⟨h.field.weaken (e := e) ⟨r,hr⟩,h.native.pull e r hr⟩

theorem liftFin (n : α → ℕ) : Native.Visible (Γ.bindFin n) (fun z => x z.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

end Native.Visible

end GI.RAM.Auxiliary.SingleExponential.Lifts
