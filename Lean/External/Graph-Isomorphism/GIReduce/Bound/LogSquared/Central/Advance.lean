module

public import GIReduce.Bound.LogSquared.Central.Abelian
public import GIReduce.Bound.LogSquared.Central.Perfect
public import GIReduce.Vector.Affine.Principal.Chain

@[expose] public section

/-!
# Shortening a normal-layer action

Check the new degree against the old width cap before constructing
the old action. Only a failed check can select the old presentation.
Only the new degree bound is used for the terminal diagonal.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Central
open GI.FiniteAlgebra GI.Vector.Affine GI.Vector.Affine.Frame
variable {p d a r k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {K : N.NormalNode}

def band (d m : ℕ) := m^6 + d^ShortClass.degreePower

abbrev Step (K : N.NormalNode) (a r : ℕ) :=
  {A : N.Advance K a r // A.quotient.size ≤ A.slots * band d N.dimension}

def shorten (A : N.Advance K a r) (Q : N.LayerMap A.layer.group)
    (h : Q.size ≤ A.slots * band d N.dimension) : Step K a r := by
  if he : Q.size ≤ A.slots * unitWidth d a N.dimension then
    have hk := Q.exact.trans A.quotient.exact.symm
    let B : N.Advance K a r := { A with
      quotient := Q
      hidden := hk.le.trans A.hidden
      width := he
      index := by rw [hk]; exact A.index }
    exact ⟨B,h⟩
  else
    exact ⟨A,A.width.trans ((Nat.le_of_not_ge he).trans h)⟩

variable [DecidableEq P] [Nontrivial N.V] (he : IsField (N.action.intertwiners ⊤))
    (hs : N.action.Simple)

def commutative (u : N.AbelianLayer K) : Step K a r :=
  shorten (u.advance he) (abelian u he).val (by
    change _ ≤ 1 * band d N.dimension
    rw [one_mul]
    exact (abelian u he).property.trans (Nat.le_add_right _ _))

theorem description (u : N.PerfectLayer K) (h : GI.Simple.ExceptionalAut.{0} d a) (r : ℕ) :
    let A : N.Advance K a r := u.advance he hs h
    A.layer = u.w.upper ∧ A.slots = u.w.points.length := by
  dsimp only [PerfectLayer.advance]
  split
  · exact ⟨rfl,rfl⟩
  split <;> exact ⟨rfl,rfl⟩

def semisimple (u : N.PerfectLayer K) (main : CFSG) : Step K Chief.tablePower r := by
  let A : N.Advance K Chief.tablePower r := u.advance he hs main.aut
  have ht := description he hs u main.aut r
  let hx : ∀ (D : N.NormalNode), D = u.w.upper →
      {Q : N.LayerMap D.group // Q.size ≤ A.slots * band d N.dimension} := by
    intro D hD
    subst D
    exact ⟨(perfect u main).val,(perfect u main).property.trans (by
      rw [show A.slots = _ from ht.2]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩
  exact shorten A (hx A.layer ht.1).val (hx A.layer ht.1).property

end GI.LogSquared.Central
