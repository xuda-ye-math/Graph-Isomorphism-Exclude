module

public import Isomorphism.LogSquared.CentralRAM.Collect
public import Isomorphism.LogSquared.RecoveryRAM.Descent
public import GIReduce.Bound.LogSquared.Central.Survey

@[expose] public section

/-! # A single interruption test for packing and settling the chief series -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CentralRAM
open GI.Vector.Affine GI.Vector.Affine.Frame GI.FiniteAlgebra
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0,0} p P d} {K : N.NormalNode}

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Principal
open GI.RAM.First.Affine.Chart.Seed (Matches stages)
variable {α : Type} {Γ : Formula.Context α}
set_option maxRecDepth 3200
set_option maxHeartbeats 650000

open GI.LogSquared.Central (Step Pack Exit)
open GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Leaf)
open GI.RAM.First.Labels
variable {j : ℕ}
namespace Survey
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
open GI.Vector.Affine.Frame.Chief (search Settled)
open scoped IsMulCommutative
variable (main : GI.CFSG) (r : ℕ) (u : Leaf j)

def part (C : u.M.Restriction) : Leaf j where
  d := u.d
  hd := u.hd
  N := u.N
  p := u.p
  P := u.P
  M := C.child
  m := u.m
  u := u.u.comp C.embed
  view := u.view.child C
  x := Principal.zeroJob C.child
  h := Central.envelope C u.h
  hn := C.positive
  hs := C.simple

abbrev attempt := (Position.first u).result main r

def interruptFor : Exit u.M (Position.first u).node r → Option u.M.StrictRestriction
  | .restrict C => some C
  | .packed _ => (search u.M u.hs u.hn).answer.getLeft?

def interrupt := interruptFor r u (attempt main r u)

theorem signalEq (a : Exit u.M (Position.first u).node r) :
    (if (Position.atExit (u := u) r a).headD false then
       report u.u (search u.M u.hs u.hn).answer.getLeft?
     else true :: (Position.atExit (u := u) r a).drop 1) =
      report u.u (interruptFor r u a) := by cases a <;> rfl

def progress (C : u.M.Restriction) :=
  match interrupt main r (part u C) with
  | some B => C.comp B.toRestriction
  | none => C

def start := Restriction.refl u.M u.hs u.hn
def last := (progress main r u)^[u.M.dimension] (start u)

theorem stops (C : u.M.Restriction) (k : ℕ) (hk : C.child.action.weight ≤ k) :
    interrupt main r (part u ((progress main r u)^[k] C)) = none := by
  induction k generalizing C with
  | zero => exact ((C.child.action.weight_pos
      (C.child.commutant_field C.simple C.positive)).not_ge hk).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases e : interrupt main r (part u C) with
    | none =>
      have fixed : progress main r u C = C := by rw [progress,e]
      rw [fixed,Function.iterate_fixed fixed,e]
    | some B =>
      rw [progress,e]
      exact ih (C.comp B.toRestriction)
        (Nat.le_of_lt_succ ((B.weight_lt B.strict).trans_le hk))

theorem settled : interrupt main r (part u (last main r u)) = none := by
  apply stops
  change u.M.action.weight ≤ u.M.dimension
  rw [u.M.dimension_eq]
  exact u.M.action.weight_le

variable {ix : α → ℕ} {v : ∀ i, Leaf (ix i)} (h : ScanInput Γ v)
    (C : ∀ i, (v i).M.Restriction)
    (w : Recorded Γ (fun i => (v i).u) C)
include h

include w in
theorem partialInput : ScanInput Γ (fun i => part (v i) (C i)) :=
  ⟨h.degree,h.scale,w.child⟩

theorem signal : Word Γ (fun i => report (v i).u (interrupt main r (v i))) := by
  have t := Position.collect main r h
  have f := searchWord h.data (fun i => (v i).view) (fun i => (v i).hs)
    (fun i => (v i).hn) ChiefScan.refine
  apply (t.iteTop f (addTag true (strip t))).congr
  exact fun i => signalEq r (v i) (attempt main r (v i))

end Survey

end GI.LogSquared.CentralRAM
end
