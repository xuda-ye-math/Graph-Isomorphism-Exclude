module

public import GIMachine.Auxiliary.SingleExponential.Double.Site

@[expose] public section

/-!
# One true-label probe on a smaller faithful domain

Both projections use this constructor. Keep the chosen correction,
replace the opposite correction by the explicitly based subalgebra,
and leave the dimension over the prime field unchanged.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Site

variable (w : Site)

structure Probe where
  job : Job
  positive : 0 < w.j.degree
  smaller : 4 * job.degree ≤ 3 * w.j.degree
  same : job.dimension = w.j.dimension
  compact : job.env ≤ w.j.env
  convert : job.q.Reply → w.x.Restriction

variable {k : ℕ} (d : Forest.Display w.x (Fin k)) (r : Finset (Fin k))
    {A : Type} [Ring A] [Algebra (ZMod w.j.p) A] [Module Aᵐᵒᵖ w.j.V]
    [IsScalarTower (ZMod w.j.p) Aᵐᵒᵖ w.j.V]
    {m : ℕ} (a : Basis (Fin m) (ZMod w.j.p) A)
    {E : Subalgebra (ZMod w.j.p) (RowEnd (ZMod w.j.p) w.j.V)} (c : IndexedBasis (ZMod w.j.p) E)
    (P : Pair (ZMod w.j.p) (d.parts.block r) w.j.V A E) (target : w.j.V)

def child : Job where
  p := w.j.p
  F := (ZMod w.j.p)
  k := 1
  e := Basis.singleton (Fin 1) (ZMod w.j.p)
  G := d.parts.block r
  X := Fin (d.domain r).card
  V := w.j.V
  A := A
  B := E
  q := {
    letters := ⟨List.finRange _,List.nodup_finRange _,List.mem_finRange⟩
    action := d.action r
    faithful := d.faithful r
    gens := d.gens r
    top := d.gens_top r
    P := P
    m := m
    n := w.j.n
    l := c.1
    a := a
    b := w.j.b
    c := c.2
    source := w.source
    target := target }
  positive := Nat.mul_pos w.j.positive w.j.positive_degree

theorem child_degree : (w.child d r a c P target).degree = d.parts.width r :=
  (Fintype.card_fin _).trans (d.domain_size r)

theorem child_dimension : (w.child d r a c P target).dimension = w.j.dimension := by
  rw [Job.dimension_eq,Job.dimension_eq]
  exact Nat.mul_one _

theorem child_env (ha : m ≤ w.j.m ∨ m ≤ w.j.l) (hc : c.1 ≤ w.j.n*w.j.n) :
    (w.child d r a c P target).env ≤ w.j.env := by
  have h : c.1 ≤ w.j.dimension ^ 2 := hc.trans (by
    rw [pow_two,w.j.dimension_eq])
  unfold Job.env
  rw [w.child_dimension]
  change w.j.p + (m * 1 - w.j.dimension^2) + (c.1 * 1 - w.j.dimension^2) ≤ _
  unfold Job.m Job.l at ha
  omega

def probe (hs : 0 < w.j.degree) (hb : d.parts.Balanced r)
    (ha : m ≤ w.j.m ∨ m ≤ w.j.l) (hc : c.1 ≤ w.j.n*w.j.n)
    (hp : P.solutions w.source target ≠ Set.univ)
    (he : d.parts.mask r '' w.localPair.solutions w.source w.target ⊆ P.solutions w.source target) :
    w.Probe where
  job := w.child d r a c P target
  positive := hs
  smaller := by rw [w.child_degree]; exact hb.smaller
  same := w.child_dimension d r a c P target
  compact := w.child_env d r a c P target ha hc
  convert := d.parts.decode r hp (by rw [w.exact] at he; exact he)

end Site

end GI.RAM.Auxiliary.SingleExponential.Double
