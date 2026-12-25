module

public import GIReduce.Auxiliary.SingleExponential.Operators.Specified
public import GITheory.Auxiliary.SingleExponential.Operators.Relaxation

@[expose] public section

/-!
# From specified tests to an ordered family of lifts

A successful answer carries a coefficient in the original ring.
Reversing the two actions decodes that answer by one inversion.
All source and transfer lifts are taken from the displayed answers.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Operators

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite

variable {K G C V : Type*} [Field K] [Group G] [Ring C] [Algebra K C]
    [AddCommGroup V] [Module K V]
variable {B : Coefficients K G C} (P : Anchor B V)
open GI.Auxiliary.Common

namespace Question

variable {P} (Q : Question P) (x y : V) (g : G)

structure Reply where
  unit : Option Cˣ
  sound : ∀ {s}, unit = some s → Q.test x y g s
  present : unit.isSome ↔ g ∈ Q.solutions x y

namespace Reply

variable {Q x y g} (r : Q.Reply x y g)

def get (h : g ∈ Q.solutions x y) := r.unit.get (r.present.mpr h)

theorem pass (h : g ∈ Q.solutions x y) : Q.test x y g (r.get h) :=
  r.sound (Option.some_get _).symm

def reverse [Finite C] {T : Question P.flip} (t : T.Reply x y g) : T.reverse.Reply x y g where
  unit := t.unit.map fun u => (back u)⁻¹
  sound {s} h := by
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    change T.test x y g (turn _)
    rw [inv_inv,turn_back]
    exact t.sound hv
  present := by rw [Option.isSome_map,t.present,Question.reverse_iff]

def exact [Finite C] [Module.Finite K V] (hx : P.read x = 1) (hy : P.read y = 1)
    (t : P.bare.question.Reply x y g) : P.exactTest.Reply x y g where
  unit := t.unit
  sound h := (P.bare_exact hx hy g _).mp (t.sound h)
  present := t.present.trans (exists_congr fun s => P.bare_exact hx hy g s)

end Reply
end Question

namespace Probe

variable {k : Type*} [Field k] [Algebra k K] [Module k V] [IsScalarTower k K V]
    [Algebra k C] [IsScalarTower k K C] [Finite C]

variable {P} (T : Probe P)
    {q n m r : ℕ} [DecidableEq k] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]
    (d : Basis (Fin q) (ZMod p) k)
    (b : Basis (Fin n) k V)
    (a : Basis (Fin m) k (actionOver k P.post).range)
    (e : Basis (Fin r) k (algebraOver k T.E))
    (x : V) (hx : P.read x = 1) (y : V) (g : G)

def reply : T.question.Reply x y g where
  unit := T.witness d b a e x hx y g
  sound := T.witness_some d b a e x hx y g
  present := T.witness_iff d b a e x hx y g

end Probe

namespace Chart

variable {L I : Type*} [Group L] {ρ : RightAction L I}
    (A : Chart ρ G) {P} (Q : Question P) (x y : I → V)
    (all : A.joint Q x y = Set.univ) (proper : ∀ i, Q.D (x i) ≠ ⊤)
    (u : ∀ i g, Q.Reply (x i) (x (ρ.act i g)) (A.label i g))
    (v : ∀ i, Q.Reply (x i) (y i) 1)

def relax : Relaxation A Q x y where
  proper := proper
  U i g := (u i g).get (A.source Q x y all _ _ _)
  V i := (v i).get (show 1 ∈ Q.solutions (x i) (y i) by rw [(A.full Q x y).mp all]; trivial)
  source i g := (u i g).pass _
  target i := (v i).pass _

end Chart
end GI.Auxiliary.SingleExponential.Operators
