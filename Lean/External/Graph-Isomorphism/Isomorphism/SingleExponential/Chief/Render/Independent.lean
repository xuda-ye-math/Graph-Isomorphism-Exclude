module

public import Isomorphism.SingleExponential.Chief.Render.Term
public import Isomorphism.SingleExponential.Chief.Render.Travel

@[expose] public section

/-!
# Reading each ambient generator in the quotient basis

The route selects an independent operator on the original vector
space. Its fourth power induces the projective representative on
all quotient columns at once.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Coordinates.Independent
open Mixed.EvaluationRAM

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

set_option maxHeartbeats 1100000

namespace Point

variable {d : ℕ} (z : Point d) [Nontrivial z.M.V] (r : z.Row)

def independentAt (w : (z.atom r).table.AmbientAt) (h : (z.atom r).Routing w) : z.Operator :=
  (fourth z.M.powerBase.K ((z.C.independentMatrix_solves h.route).equiv
    (z.C.independentMatrix_nonzero h.route))).toLinearMap

end Point

variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}
    [∀ i, Nontrivial (z i).M.V] {r : ∀ i, (z i).Row}

private theorem Parsed.operators (p : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (u : ∀ i, ((z i).atom (r i)).table.AmbientAt)
    (h : ∀ i, ((z i).atom (r i)).Routing (u i))
    (hv : VisibleRouting Γ z r u h) :
    Spectral.Table Γ (fun i => (z i).C.scalarBasis) (fun i => (z i).M.fourthRows)
      (fun i => LinearMap.toMatrixAlgEquiv (z i).M.ambientFourthBasis
        ((z i).independentAt (r i) (u i) (h i))) :=
  p.shown.independentFourth (fun i => (h i).route) (p.routeData s u h hv)

theorem Parsed.liftsOfAgreement (p : Parsed Γ z r)
    (s : PermList Γ (fun i => ((z i).atom (r i)).gens.map ((z i).rowAct (r i))))
    (g : ∀ i, ((z i).atom (r i)).group)
    (h : ∀ x : Σ i, (z i).Index (r i) (g i), ((z x.1).atom (r x.1)).Routing
      ((z x.1).termAt (r x.1) (g x.1) x.2))
    (hv : VisibleRouting (Γ.bindFin fun i => ((z i).evalCell (r i) (g i)).D.ambient.length)
      (fun x => z x.1) (fun x => r x.1)
      (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) h)
    (ok : ∀ x : Σ i, (z i).Index (r i) (g i),
      (z x.1).Agrees (r x.1) (g x.1) x.2
        ((z x.1).independentAt (r x.1) ((z x.1).termAt (r x.1) (g x.1) x.2) (h x))) :
    Lifts Γ (fun i => (z i).evalCell (r i) (g i)) := by
  let m := fun i => ((z i).evalCell (r i) (g i)).D.ambient.length
  let T := fun i (j : (z i).Index (r i) (g i)) =>
    (z i).independentAt (r i) ((z i).termAt (r i) (g i) j) (h ⟨i,j⟩)
  apply p.shown.fromAmbient r p.row g T (fun i j => ok ⟨i,j⟩)
  have q := p.liftFin m
  exact q.operators (s.liftFin m)
    (fun x => (z x.1).termAt (r x.1) (g x.1) x.2) h hv

end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

end
