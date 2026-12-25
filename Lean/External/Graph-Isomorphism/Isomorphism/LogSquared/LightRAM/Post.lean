module

public import Isomorphism.LogSquared.LightRAM.TaskAction

@[expose] public section

/-! # A coefficient acts on the output of each matrix unit -/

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

namespace Job

variable (j : Job)

abbrev factor (a : Fin (j.B.k*j.N.m)) : End j.B.F j.N.V :=
  j.B.e a.divNat • j.mult a.modNat

def post (a : Fin (j.B.k*j.N.m)) : End j.B.F (End j.B.F j.N.V) where
  toFun T := (j.factor a).comp T
  map_add' _ _ := by ext; simp
  map_smul' c T := by
    apply LinearMap.ext
    intro v
    exact map_smul (j.factor a) c (T v)

theorem post_apply (a : Fin (j.B.k*j.N.m)) (T : End j.B.F j.N.V) :
    j.post a T = op (j.B.e a.divNat • j.N.a a.modNat) • T := by
  ext v
  rw [op_smul]
  change j.B.e a.divNat • (op (j.N.a a.modNat) • T v) =
    (j.B.e a.divNat • op (j.N.a a.modNat)) • T v
  rw [smul_assoc]

theorem post_entry (a : Fin (j.B.k*j.N.m)) (r s : Fin (j.N.n*j.N.n)) :
    (unitsBasis j.N.b).repr (j.post a (unitsBasis j.N.b r)) s =
      if r.modNat.val = s.modNat.val then
        j.B.e a.divNat * j.N.b.repr (j.coefficient a.modNat r.divNat) s.divNat
      else 0 := by
  rw [matrix_entry,PointBoard.Correction.unit_eq]
  change j.N.b.repr (j.factor a (((j.N.b.coord r.modNat).smulRight
    (j.N.b r.divNat)) (j.N.b s.modNat))) s.divNat = _
  rw [LinearMap.smulRight_apply,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
  simp only [Fin.val_inj]
  by_cases e : s.modNat = r.modNat
  · simp only [e,ite_true,one_smul,factor,LinearMap.smul_apply,map_smul,
      Finsupp.smul_apply,smul_eq_mul]
    rfl
  simp [e,Ne.symm e]

end Job

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
