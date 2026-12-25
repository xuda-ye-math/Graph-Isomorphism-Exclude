module

public import GIReduce.Position.Batches.PrimeSpan

@[expose] public section

/-! # A correcting unit from a prime-field comparison of the two spans -/

noncomputable section
set_option autoImplicit false
namespace GI.Position.Batches.Context

open GI.FiniteAlgebra Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  (D : Context F H V C) {p k m n : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin m) F C) (b : Basis (Fin n) F V)
  (rs ts : List V) (g : H)

def primeRaw : Option Cᵐᵒᵖ := by
  let : Algebra (ZMod p) C := Algebra.compHom _ (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_compHom _ _ _
  let : IsScalarTower (ZMod p) Cᵐᵒᵖ V :=
    ⟨fun r c v => smul_assoc (algebraMap (ZMod p) F r) c v⟩
  exact PrimeSpan.run d a b (D.movedRows rs g) ts

theorem primeRaw_some {u : Cᵐᵒᵖ} (h : D.primeRaw d a b rs ts g = some u) :
    IsUnit u ∧ (rowSpan F (D.movedRows rs g)).map (coeffAction F C V u) = rowSpan F ts := by
  let : Algebra (ZMod p) C := Algebra.compHom _ (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) F)
  let : IsScalarTower (ZMod p) F V := IsScalarTower.of_compHom _ _ _
  let : IsScalarTower (ZMod p) Cᵐᵒᵖ V :=
    ⟨fun r c v => smul_assoc (algebraMap (ZMod p) F r) c v⟩
  exact PrimeSpan.success d a b _ _ h

variable [DecidableEq F]

def primeCorrection : Option Cˣ :=
  (D.primeRaw d a b rs ts g).pmap (p := IsUnit) (fun u hu => withInverse a u.unop hu.unop)
    (fun _ h => (D.primeRaw_some d a b rs ts g h).1)

theorem primeCorrection_some {u : Cˣ} (h : D.primeCorrection d a b rs ts g = some u) :
    (rowSpan F rs).map (D.move g u).toLinearMap = rowSpan F ts := by
  obtain ⟨z,hz,he,rfl⟩ := Option.pmap_eq_some_iff.mp h
  rw [← D.moved_map]
  exact (D.primeRaw_some d a b rs ts g he).2

theorem primeCorrection_iff :
    (D.primeCorrection d a b rs ts g).isSome ↔ D.aligns (rowSpan F rs) (rowSpan F ts) g := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h
    exact ⟨u,D.primeCorrection_some d a b rs ts g hu⟩
  · rintro ⟨u,hu⟩
    let : Algebra (ZMod p) C := Algebra.compHom _ (algebraMap (ZMod p) F)
    let : IsScalarTower (ZMod p) F C := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) F)
    let : IsScalarTower (ZMod p) F V := IsScalarTower.of_compHom _ _ _
    let : IsScalarTower (ZMod p) Cᵐᵒᵖ V :=
      ⟨fun r c v => smul_assoc (algebraMap (ZMod p) F r) c v⟩
    rw [primeCorrection,Option.isSome_pmap]
    apply (PrimeSpan.exists_unit d a b (D.movedRows rs g) ts).mpr
    exact ⟨Units.opEquiv.symm (op u),(D.moved_map rs g u).trans hu⟩

end GI.Position.Batches.Context
