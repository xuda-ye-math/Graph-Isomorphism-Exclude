module

public import GIReduce.Bound.Height.Refine.Rank

@[expose] public section

/-!
# Reusable inputs for one-sided row tests

On every trace, each stored input is a nonempty paired coset
with a compressed generator list. Its full independent closure
is rebuilt before the next restriction. Invalid answers are
detected by the homogeneous generator test.
-/

namespace GI.Faithful.Linked.Presented.Side

open GI.Service

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (A B : x.Side)

variable (u : Perm n)

structure Packet where
  value : GeneratorCoset (A.Product B)
  inside : value.solutions ⊆ A.equality B u
  full : A.FullRows B u value.solutions
  short : value.generators.length ≤ ((s+n)+(s+n))^2

variable (z : GeneratorCoset (A.Product B)) (hz : z.solutions ⊆ A.equality B u)

def compressed : GeneratorCoset (A.Product B) :=
  let v := A.enlarged B z u hz
  ⟨Tables.Fibers.compress (A.covers B) v.generators,v.rep⟩

theorem compressed_eq :
    (A.compressed B u z hz).solutions = A.envelope B u z.solutions :=
  (Tables.shrink_exact (A.covers B) (some (A.enlarged B z u hz))).trans
    (A.enlarged_eq B z u hz)

def packet : A.Packet B u where
  value := A.compressed B u z hz
  inside := by rw [A.compressed_eq]; exact A.envelope_le _ _ _
  full := by rw [A.compressed_eq]; exact A.envelope_full _ _ _
  short := Tables.Fibers.compress_length _ _

theorem packet_eq : (A.packet B u z hz).value.solutions = A.envelope B u z.solutions :=
  A.compressed_eq B u z hz

variable [DecidableEq Q]

def accept : Answer (A.Product B) → Option (A.Packet B u)
  | none => none
  | some w =>
    if h : A.pairCheck B u w = true then some (A.packet B u w ((A.pairCheck_iff B u w).mp h))
    else none

theorem accept_some :
    A.accept B u (some z) = some (A.packet B u z hz) := by
  simp only [accept,dite_eq_left ((A.pairCheck_iff B u z).mpr hz)]

end GI.Faithful.Linked.Presented.Side
