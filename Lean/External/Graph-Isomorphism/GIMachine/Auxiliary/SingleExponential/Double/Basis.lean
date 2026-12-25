module

public import GIMachine.Auxiliary.SingleExponential.Double.Job
public import GIMachine.Quartic.Affine.Scalars.Coordinates
public import GIMachine.Quartic.Affine.Radical.Coordinates

@[expose] public section

/-!
# Prime coordinates of the two coefficient actions

Expand every native coordinate in the extension basis. A native
coefficient occupies one consecutive group of residues. The use of
opposite algebras agrees with the left actions on vectors.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite

open ExtensionRows Elimination

namespace Job

variable (j : Job)

scoped instance primeSpace : Module (ZMod j.p) j.V :=
  Module.compHom j.V (algebraMap (ZMod j.p) j.F)

scoped instance primeLeft : Algebra (ZMod j.p) j.Aᵐᵒᵖ :=
  Algebra.compHom j.Aᵐᵒᵖ (algebraMap (ZMod j.p) j.F)

scoped instance primeRight : Algebra (ZMod j.p) j.Bᵐᵒᵖ :=
  Algebra.compHom j.Bᵐᵒᵖ (algebraMap (ZMod j.p) j.F)

scoped instance vectorTower : IsScalarTower (ZMod j.p) j.F j.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

scoped instance leftTower : IsScalarTower (ZMod j.p) j.F j.Aᵐᵒᵖ :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

scoped instance rightTower : IsScalarTower (ZMod j.p) j.F j.Bᵐᵒᵖ :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

abbrev m := j.q.m * j.k
abbrev n := j.q.n * j.k
abbrev l := j.q.l * j.k
abbrev a := tower j.e (j.q.a.map (opLinearEquiv j.F))
abbrev b := tower j.e j.q.b
abbrev c := tower j.e (j.q.c.map (opLinearEquiv j.F))
abbrev columns := (Coordinates.fromBasis j.b).tests
abbrev vector (v : j.V) := row j.columns v
abbrev matrix (f : j.V → j.V) := rows j.columns ((List.finRange j.n).map (fun i => f (j.b i)))
abbrev left (r : Fin j.m) := j.matrix (fun v => j.a r • v)
abbrev right (r : Fin j.l) := j.matrix (fun v => j.c r • v)
abbrev lift (g : j.G) := j.matrix (j.q.P.D.action.act g)
abbrev fieldTable := Affine.Radical.table j.e
abbrev leftTable := Affine.Radical.table j.a
abbrev rightTable := Affine.Radical.table j.c

theorem basis_width : j.columns.length = j.n := by
  simp only [columns,Coordinates.fromBasis,List.length_map,List.length_finRange]

theorem vector_coord (v : j.V) (i : Fin j.q.n) (r : Fin j.k) :
    j.b.repr v (finProdFinEquiv (i,r)) = j.e.repr (j.q.b.repr v i) r :=
  tower_repr _ _ _ _ _

theorem left_action (i : Fin j.q.m) (r : Fin j.k) (v : j.V) :
    j.a (finProdFinEquiv (i,r)) • v = j.e r • (op (j.q.a i) • v) := by
  rw [a,tower_apply,Basis.map_apply,smul_assoc]
  rfl

theorem right_action (i : Fin j.q.l) (r : Fin j.k) (v : j.V) :
    j.c (finProdFinEquiv (i,r)) • v = j.e r • (op (j.q.c i) • v) := by
  rw [c,tower_apply,Basis.map_apply,smul_assoc]
  rfl

end Job

end GI.RAM.Auxiliary.SingleExponential.Double
