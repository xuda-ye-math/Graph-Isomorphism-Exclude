module

public import Isomorphism.First.Caller.Active.Run
public import GIReduce.Table.Label.Scale
public import GIReduce.Table.Quartic.Copies
public import GIMachine.First.Quartic.Restriction.Wire

@[expose] public section

/-!
# Interface of the point leaf of a label scheme

The header is shared throughout the whole scheme. A point leaf carries its
index, followed by the rectangle of live labels and answers.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.RAM.First.Quartic.Restriction
open GI.Tables GI.Tables.Label

structure TerminalInput where
  D : Domain
  W : ℕ
  M : Subgroup D.H
  K : Subgroup D.H
  I : Type
  J : Type
  p : Point M K
  L : Side D.H I
  B : Side D.H J
  c : Grid D.H I J
  bounded : p.BoundedBy D.B.d W
  listed : Fixed.Quartic.ListedLayer p.layer D.B.d
  small : Small D.B.p c

namespace TerminalInput

variable (T : TerminalInput)

def header := pair T.D.header (Codec.nat.put T.W ++ shared T.D.S.base T.p.layer)

def input := pair T.header (Codec.nat.put T.p.atPoint.val ++ rect T.D.S.base T.L T.B T.c)

def task := T.p.solve T.D.S T.D.B.r T.D.B.t T.D.B.hd T.L T.B T.c

def output := T.D.wire (T.task.run T.D.B.f)

def log := T.task.requests T.D.B.f

def Executes : Prop :=
  Run (fun t : TerminalInput => t.D.B) input output log

theorem order (a : Fin T.p.clusters) : (T.p.lifts T.D.S a).length ≤ T.W := by
  rw [Point.lifts_count]
  have h := T.bounded.localOrder a (T.listed.long a)
  rwa [min_eq_left (T.listed.small a)] at h

end TerminalInput

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
