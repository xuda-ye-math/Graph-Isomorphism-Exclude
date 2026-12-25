module

public import GITheory.FPT.Classification
public import GITheory.FPT.Local
public import GIReduce.Bound.Ordinary.Nonprincipal.Auxiliary
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.Ports

@[expose] public section

/-!
# Addresses of actual nonprincipal requests

The request carries its original interval proof on both direct
and copied paths. The structural step uses the label of the parent,
even if the task was produced inside the two-copy calculation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.OrbitSolver

open GI.Bound GI.Tasks GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Elementary
open GI.Abelian.Preliminary GI.Vector.Affine
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k e : ℕ} {j u : Internal d} {hd : 5 ≤ d} {p : Monomial}
    {R : Ordinary.Frame j} {F : Ordinary.Frame u}

universe n i

variable {B : GI.Tasks.Branch.{n,i,0}} {z : B.Node}
    (P : (auxiliary R p e hd k).Ports B z)
    (models : GI.CFSG.Factors) (estimates : Height.OuterBudget.EstimatesAt GI.CFSG.Scale.floor)
    (he : F.Exact) (h : R.Raised F p e)
    (hz : B.label z = F.taskLabel)

def addresses (x : F.Equation hd k) : x.AllSeedPorts B z := by
  intro w hn hx y hy
  let t : Payload R p e hd k := ⟨u,F,he,h,x,hx,w,hn,⟨y,hy⟩⟩
  exact P t t.price le_rfl (hz.symm ▸ x.orbit_step hx models estimates w hn)

def copyAddresses (c : GeneratorCoset F.Fiber)
    (hs : R.Raised (F.originalFrame c) p e) (y : (F.originalFrame c).Equation hd k) :
    y.AllSeedPorts B z := by
  intro w hn hy q hq
  let t : Payload R p e hd k :=
    ⟨_,F.originalFrame c,F.original_top he c,hs,y,hy,w,hn,⟨q,hq⟩⟩
  exact P t t.price le_rfl (hz.symm ▸ Equation.orbit_copy_step models estimates c y hy w hn)

end GI.Faithful.Ordinary.OrbitSolver
