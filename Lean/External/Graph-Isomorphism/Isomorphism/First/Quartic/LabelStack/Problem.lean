module

public import Isomorphism.First.Caller.Active.Run
public import GIMachine.First.Quartic.LabelScheme.Profile
public import GIReduce.Table.Quartic.Copies
public import GIReduce.Table.Label.Price

@[expose] public section

/-!
# Public contract for an arbitrary sparse labelled scheme

The input contains a shared point layer, a unary allowance, the plan
and a rectangle. The local width of the recursive machine will be
polynomial in the larger of the incoming size and the ambient reserve.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic
open GI.Tables GI.Tables.Label GI.Faithful

structure Problem where
  D : Domain
  W : ℕ
  n : ℕ
  m : ℕ
  ρ : RightAction D.H (Fin n)
  σ : RightAction D.H (Fin m)
  P : Layer ρ σ
  M : Subgroup D.H
  K : Subgroup D.H
  scheme : Scheme D.H M K
  I : Type
  J : Type
  [left : DecidableEq I]
  [right : DecidableEq J]
  L : Side D.H I
  B : Side D.H J
  c : Grid D.H I J
  a : ℕ
  b : ℕ
  native : LabelScheme.Native P scheme
  listed : Fixed.Quartic.ListedLayer P D.B.d
  bounded : scheme.BoundedBy D.B.d W
  fits : scheme.Fits a b
  ha : a ≤ W
  hb : b ≤ W
  hl : L.rows.length * b ≤ W
  hr : B.rows.length * b ≤ W
  small : Small D.B.p c

attribute [instance] Problem.left Problem.right

namespace Problem

variable (z : Problem)

def header := pair z.D.header (Codec.nat.put z.W ++ Restriction.shared z.D.S.base z.P)

def input := Restriction.envelope z.D.S.base z.L z.B z.c z.header
  (LabelScheme.profile z.D.S.base z.scheme)

def task := z.scheme.run z.D.S z.D.B.r z.D.B.t z.D.B.hd z.L z.B z.c

def output := z.D.wire (z.task.run z.D.B.f)

def log := z.task.requests z.D.B.f

def Executes : Prop := Run (fun z : Problem => z.D.B) input output log

end Problem

end GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
