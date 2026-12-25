module

public import Isomorphism.LogSquared.LightRAM.Ready
public import GIReduce.Position.Batches.PrimeCorrection
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Units.Solver

@[expose] public section

/-! # The prime-field test reads the unit in the original coefficient algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches.Context.PrimeSpan
open GI.Position.Batches.Context (coeffAction)

namespace Job

variable (t : Job)

abbrev primeAlg : Algebra (ZMod t.B.p) t.N.C :=
  Algebra.compHom _ (algebraMap (ZMod t.B.p) t.B.F)
attribute [local instance] primeAlg

abbrev primeTower : IsScalarTower (ZMod t.B.p) t.B.F t.N.C :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
abbrev rightTower : IsScalarTower (ZMod t.B.p) t.N.Cᵐᵒᵖ t.N.V :=
  ⟨fun a c v => smul_assoc (algebraMap (ZMod t.B.p) t.B.F a) c v⟩
attribute [local instance] primeTower rightTower

abbrev coeffBasis := (tower t.B.e t.N.a).map (opLinearEquiv (ZMod t.B.p))
abbrev coeffRep := coeffAction (ZMod t.B.p) t.N.C t.N.V
abbrev coeffRow (v : t.N.Cᵐᵒᵖ) := Elimination.row (Coordinates.fromBasis t.coeffBasis).tests v

def unitJob (l r : List t.N.V) : UnitRAM.Job where
  p := t.B.p
  A := t.N.Cᵐᵒᵖ
  V := t.N.V
  m := t.N.m * t.B.k
  n := t.N.n * t.B.k
  a := t.coeffBasis
  b := tower t.B.e t.N.b
  ρ := t.coeffRep
  rs := GI.Position.Batches.Context.PrimeSpan.expand t.B.e l
  ts := GI.Position.Batches.Context.PrimeSpan.expand t.B.e r

theorem coeffFaithful (h : t.faithful) : Function.Injective t.coeffRep := by
  intro u v e
  apply h
  ext w
  exact DFunLike.congr_fun e w

theorem unitJob_run (l r : List t.N.V) (g : t.N.A.ambient) :
    (t.unitJob (t.N.D.movedRows l g) r).run =
      t.N.D.primeRaw t.B.e t.N.a t.N.b l r g := rfl

theorem primeRaw_eq (l r : List t.N.V) (g : t.N.A.ambient) :
    (t.N.D.primeCorrection t.B.e t.N.a t.N.b l r g).map (fun u => op u.val) =
      (t.unitJob (t.N.D.movedRows l g) r).run := by
  rw [t.unitJob_run]
  unfold GI.Position.Batches.Context.primeCorrection
  have eq : ∀ (o : Option t.N.Cᵐᵒᵖ) (h : ∀ u ∈ o, IsUnit u),
      (o.pmap (p := IsUnit) (fun u hu => withInverse t.N.a u.unop hu.unop) h).map
        (fun u => op u.val) = o := by
    rintro (_|u) _ <;> rfl
  exact eq _ _

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
