module

public import GIReduce.Abelian.Types.RegularFrame
public import GIReduce.Abelian.Types.Transfer
public import GIReduce.Table.Entries

@[expose] public section

/-!
# Computing the synchronized denominator from one vector reply

The query asks for the stabilizer of the identity operator in the
original kernel cover. The output is compressed even on an invalid
reply. A valid reply determines the complete synchronized kernel.
-/

namespace GI.Vector.Affine.Frame.Types

open GI.FiniteAlgebra Module GI.FiniteAlgebra.Solvable GI.Abelian.Types
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    (N : Frame.{0,0} p P d) (s : List N.G)

open GI.FiniteAlgebra.Transport

variable (a : Labels N s)

abbrev Probe := (regularFrame N s a).V → (regularFrame N s a).V →
    Tables.Answer (regularFrame N s a).G

variable (B : Probe N s a)

def probeReply : Tables.Answer (listGroup s) :=
  B (1 : (component a).operators) (1 : (component a).operators)

def ProbeValid : Prop :=
  answers (probeReply N s a B) = {g | (regularFrame N s a).action.act g
    (1 : (component a).operators) = (1 : (component a).operators)}

theorem valid_of_image (h : answers (probeReply N s a B) =
    (component a).left.rangeRestrict ⁻¹'
      {g | (Regular.action (component a)).act g 1 = 1}) :
    ProbeValid N s a B := h

variable [DecidableEq P]

def probeRows : List (listGroup s) :=
  (regularFrame N s a).domain.reduce
    (((probeReply N s a B).map GeneratorCoset.generators).getD [])

theorem probe_bound : (probeRows N s a B).length ≤ Fintype.card P ^ 2 :=
  (regularFrame N s a).domain.reduce_bound _

theorem probe_eq (h : ProbeValid N s a B) :
    listGroup (probeRows N s a B) = (component a).left.ker := by
  rw [ProbeValid,regular_exact] at h
  refine ((regularFrame N s a).domain.reduce_eq
    (((probeReply N s a B).map GeneratorCoset.generators).getD [])).trans ?_
  cases hr : probeReply N s a B with
  | none =>
    rw [hr] at h
    exact (Set.notMem_empty _ (h.ge (Subgroup.one_mem _))).elim
  | some z =>
    rw [hr] at h
    change RightSet (listGroup z.generators) z.rep = _ at h
    have he : ((component a).left.ker : Set _) = RightSet (component a).left.ker 1 := by
      ext x
      rw [mem_rightSet,inv_one,mul_one]
      rfl
    exact ((rightSet_eq_iff _ _ _ _).mp (h.trans he)).1

variable [(listGroup s).Normal] (hs : N.action.Simple) (hn : 0 < N.dimension)
    {Q : Type} [Group Q] (D : Projection (listGroup s) Q)

def allRows := denominator N s hs hn a (probeRows N s a B) D

theorem allRows_eq (h : ProbeValid N s a B) :
    let _ := labelType N s hs hn
    listGroup (allRows N s a B hs hn D) = (D.denote N.action).ker :=
  denominator_eq N s hs hn a _ D (probe_eq N s a B h)

theorem allRows_bound :
    (allRows N s a B hs hn D).length ≤ (roster N s hs hn).length * Fintype.card P ^ 2 :=
  (denominator_length N s hs hn a _ D).trans (Nat.mul_le_mul_left _ (probe_bound N s a B))

end GI.Vector.Affine.Frame.Types
