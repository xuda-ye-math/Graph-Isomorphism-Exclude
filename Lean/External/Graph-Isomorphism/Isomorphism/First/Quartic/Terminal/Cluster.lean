module

public import Isomorphism.First.Quartic.Terminal.Input
public import Isomorphism.First.Quartic.Terminal.Grid

@[expose] public section

/-!
# Access to a single pair of clusters

The only auxiliary inputs are a source and target cluster and the rank of
a local permutation. The other fields come from the shared header and the
padded matrix of the point comparison.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active.Terminal

open GI.RAM GI.RAM.First.Labels GI.Tables GI.Tables.Label

namespace TerminalInput

variable (T : TerminalInput)

def padded := T.p.pad T.D.S T.L T.B T.c

def full := pair T.header (grid T.D T.padded)

end TerminalInput

structure Cluster where
  T : TerminalInput
  a : Fin T.p.clusters
  b : Fin T.p.clusters

namespace Cluster

variable (C : Cluster)

def input := Codec.nat.put C.b.val ++ (Codec.nat.put C.a.val ++ C.T.full)

def transport := transporter C.T.D.S.base C.T.p.outer C.a C.b

def reachable := C.transport.isSome

def task := C.T.p.pair C.T.D.S C.T.D.B.r C.T.D.B.t C.T.D.B.hd C.T.padded C.a C.b

end Cluster

structure Matched where
  C : Cluster
  z : GeneratorCoset C.T.D.H
  aligned : C.transport = some z

namespace Matched

variable (A : Matched)

def input := A.C.input

def lifts := A.C.T.p.lifts A.C.T.D.S A.C.a

theorem length : A.lifts.length ≤ A.C.T.W := A.C.T.order A.C.a

def selected (j : Fin A.lifts.length) :=
  A.C.T.p.layer.selected A.C.a A.C.T.padded A.z.rep (A.lifts.get j)

theorem small (j : Fin A.lifts.length) (z : Answer A.C.T.D.H) (h : z ∈ A.selected j) :
    Compact A.C.T.D.B.p z := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact A.C.T.p.pad_small A.C.T.D.S A.C.T.L A.C.T.B A.C.T.c A.C.T.small x _

end Matched

structure Choice where
  A : Matched
  j : Fin A.lifts.length

namespace Choice

variable (q : Choice)

def input := Codec.nat.put q.j.val ++ q.A.input

def selected := q.A.selected q.j

def output := First.Listed.Merge.stream q.A.C.T.D.S.base q.selected

end Choice

end GI.Graph.FirstPlans.Frame.Layers.Active.Terminal
