module

public import GIReduce.Position.Batches.Mixed.Finish
public import GIReduce.Position.Equalizer.Intersect

@[expose] public section

/-!
# Answering the three kinds of intersection and the recursive edge

A vector edge invokes the smaller mixed problem. Every intersection
uses the anchored equalizer on the same faithful domain. The vector side
receives the whole layout and both generator lists after compression.
-/

noncomputable section

namespace GI.Position.Batches.Mixed.Node

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module BudgetTest Coupling

universe u
variable {G P : Type} {ι F : Type*} {t : ℕ} [Group G] [DecidableEq ι] [Field F]
  (N : Node.{u} G ι P F t) (C : N.Cover)
  [Fintype P] [DecidableEq P] [DecidableEq G] [DecidableEq F] [Finite G]
  (ops : Operations.{u} P F)

abbrev BasisAt := ∀ (i : C.p.Index) (q : N.Vector C.p i), N.Valid C.p i q → N.Coefficients C.p i q

variable (basis : N.BasisAt C)

abbrev Next := ∀ (i : C.p.Index) (q : N.Vector C.p i) (h : N.Valid C.p i q),
  (N.child C.p i q h (basis i q h)).Result

def intersection (q : Pair N.L) : q.Reply :=
  let := N.R.actualEq
  let d := N.R.domain.restrict N.η N.R.injective
  Equalizer.solve d N.R.positionsDomain q (N.A.ambient.subtype_injective.comp N.R.injective)

def ambientIntersection (q : Pair N.A.ambient) : q.Reply :=
  let := N.A.ambientEq
  Equalizer.solve N.R.domain N.R.positionsDomain q N.A.ambient.subtype_injective

def projectedIntersection (i : C.p.Index) (q : Pair (N.A.retainedGroup N.η C.p i)) : q.Reply :=
  let R := N.R.child C.p i
  let := R.actualEq
  let d := R.domain.restrict _ R.injective
  Equalizer.solve d R.positionsDomain q
    ((N.A.shrink (C.p.atRow i)).ambient.subtype_injective.comp R.injective)

variable (next : N.Next C basis)

def dispatch : Service C.p N.D N.hc C.covers N.x
  | ⟨.inl ⟨i,.inl q⟩,h⟩ => ULift.up (N.returnChild C.p i q h (basis i q h) (next i q h))
  | ⟨.inl ⟨i,.inr (.inl q)⟩,_⟩ => ULift.up (N.projectedIntersection C i q)
  | ⟨.inl ⟨_,.inr (.inr q)⟩,_⟩ => ULift.up (N.ambientIntersection q)
  | ⟨.inr q,_⟩ => N.intersection q

variable {c k : ℕ} [Fact c.Prime] [Algebra (ZMod c) F] (e : Basis (Fin k) (ZMod c) F)
  [Finite F] (ht : 0 < t) (hd : N.degree ≤ 2^t)

def relaxed :=
  (N.R.certified C.p N.D N.hc C.covers e N.a N.b N.x N.y).run (N.dispatch C basis next)

include ht in
omit [Finite F] in
theorem relaxed_exact : answers (N.relaxed C basis next e) =
    (N.family C).relaxed N.x N.y (N.R.corrections N.D e N.a N.b N.x) N.η :=
  N.R.certified_exact C.p N.D N.hc C.covers N.x N.y _ e N.a N.b C.active ht

def step : N.Result :=
  N.finish C ops ht hd (N.R.corrections N.D e N.a N.b N.x)
    (N.relaxed C basis next e) (N.relaxed_exact C basis next e ht)

end GI.Position.Batches.Mixed.Node
