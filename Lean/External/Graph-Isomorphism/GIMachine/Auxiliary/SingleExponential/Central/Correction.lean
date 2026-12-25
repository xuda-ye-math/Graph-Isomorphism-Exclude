module

public import GIMachine.Auxiliary.SingleExponential.Central.Problem
public import GITheory.Group.Semisimple.CentralProjection

@[expose] public section

/-!
# Recovering signed lifts by commutators

A commutator is unchanged if either input lift is multiplied by a
central scalar. For conjugation, only the inner element needs to be
signed. These two identities let normal closure start with arbitrary
matched lifts of the original generators.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

open Central.Matrices
open scoped commutatorElement

namespace Problem

variable (P : Problem) (g h : P.v.G)

abbrev rep := chosen P.ρ P.one P.s.b P.s.first (split P.ρ P.one P.hs g)

theorem rep_label : label P.ρ P.one (P.rep g) = g :=
  DFunLike.congr_fun (split_down P.ρ P.one P.hs) g

theorem rep_class : q P.ρ P.one (P.rep g) = split P.ρ P.one P.hs g :=
  recover P.ρ P.one P.s.b P.s.first _

theorem product :
    P.signed.matrix (g*h) =
      Central.orient P.s.b P.s.first (P.signed.matrix g * P.signed.matrix h) := by
  change value P.ρ P.one P.s.b P.s.first (split P.ρ P.one P.hs (g*h)) = _
  rw [map_mul,value_mul]
  rfl

theorem inverse :
    P.signed.matrix g⁻¹ = Central.orient P.s.b P.s.first (P.signed.matrix g)⁻¹ := by
  change value P.ρ P.one P.s.b P.s.first (split P.ρ P.one P.hs g⁻¹) = _
  rw [map_inv,value_inv]
  rfl

theorem bracket (u v : P.s.operators) (hu : Model.Matches P.ρ g u)
    (hv : Model.Matches P.ρ h v) :
    P.signed.matrix ⁅g,h⁆ = Central.orient P.s.b P.s.first ⁅u,v⁆ := by
  let a : group P.ρ P.one := ⟨(g,u),hu⟩
  let b : group P.ρ P.one := ⟨(h,v),hv⟩
  have e : ⁅P.rep g,P.rep h⁆ = ⁅a,b⁆ :=
    CentralProjection.commutator_eq (label P.ρ P.one) (central P.ρ P.one)
      (P.rep_label g) (P.rep_label h)
  change value P.ρ P.one P.s.b P.s.first (split P.ρ P.one P.hs ⁅g,h⁆) = _
  rw [map_commutatorElement,← P.rep_class,← P.rep_class,← map_commutatorElement,
    e,value_mk,map_commutatorElement]
  rfl

theorem conjugate (u : P.s.operators) (hu : Model.Matches P.ρ g u) :
    P.signed.matrix (g*h*g⁻¹) =
      Central.orient P.s.b P.s.first (u * P.signed.matrix h * u⁻¹) := by
  let a : group P.ρ P.one := ⟨(g,u),hu⟩
  have e : P.rep g * P.rep h * (P.rep g)⁻¹ = a * P.rep h * a⁻¹ := by
    change MulAut.conj _ _ = MulAut.conj _ _
    rw [conj_eq_commutatorElement_mul,conj_eq_commutatorElement_mul]
    exact congrArg (· * P.rep h) (CentralProjection.commutator_eq_left
      (label P.ρ P.one) (central P.ρ P.one) (x' := a) (P.rep_label g) _)
  change value P.ρ P.one P.s.b P.s.first (split P.ρ P.one P.hs (g*h*g⁻¹)) = _
  rw [map_mul,map_mul,map_inv,← P.rep_class,← P.rep_class,← map_inv,← map_mul,← map_mul,
    e,value_mk,map_mul,map_mul,map_inv]
  rfl

end Problem

end GI.RAM.Auxiliary.SingleExponential.Lifts
