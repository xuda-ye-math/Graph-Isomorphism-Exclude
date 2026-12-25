module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Basic

@[expose] public section

/-!
# Building the final chief series from the top down

A tail starts at an actual normal node, so adjoining the previous step
requires no change of ambient group or quotient. All scalar-center
certificates survive the insertion of a new first index.
-/

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {B U : N.NormalNode}

structure Tail (N : Frame.{0,0} p P d) (B : N.NormalNode) where
  n : ℕ
  level : Fin (n+1) → N.NormalNode
  first : level 0 = B
  last : (level (Fin.last n)).group = ⊤
  link : ∀ i : Fin n, N.ChiefLink (level i.castSucc) (level i.succ)
  center : ∀ i, N.action.layerCenter (level i).group = N.action.intertwiners ⊤

namespace Tail

def finish (ht : B.group = ⊤) (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤) :
    Tail N B where
  n := 0
  level _ := B
  first := rfl
  last := ht
  link := Fin.elim0
  center _ := hc

def prepend (T : Tail N U) (h : N.ChiefLink B U)
    (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤) : Tail N B where
  n := T.n+1
  level := Fin.cons B T.level
  first := Fin.cons_zero _ _
  last := by
    rw [show Fin.last (T.n+1) = (Fin.last T.n).succ from rfl,Fin.cons_succ]
    exact T.last
  link i := by
    cases i using Fin.cases with
    | zero =>
      rw [show (0 : Fin (T.n+1)).castSucc = 0 from rfl,Fin.cons_zero,Fin.cons_succ,T.first]
      exact h
    | succ j =>
      rw [show j.succ.castSucc = j.castSucc.succ from rfl,Fin.cons_succ,Fin.cons_succ]
      exact T.link j
  center i := by
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact hc
    | succ j => rw [Fin.cons_succ]; exact T.center j

def complete (T : Tail N B) (hb : B.group = ⊥) (hs : N.action.Simple) (hn : 0 < N.dimension) :
    N.Chief where
  simple := hs
  positive := hn
  n := T.n
  level := T.level
  first := by rw [T.first,hb]
  last := T.last
  link := T.link
  center := T.center

end Tail
end GI.Vector.Affine.Frame.Chief
