module

public import GIReduce.Bound.Height.Refine.Packet

@[expose] public section

/-!
# The two normalized rows at termination

The left and right cosets are retained in the computed common
subgroup. Their generator counts hold independently of the
correctness of the calls. Only actual terminating traces require
the coverage and shifted-coset statements.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {u : Perm n}

namespace Packet

variable (p : A.Packet B u)

abbrev C := A.normalized B p.value

theorem left : p.C.Inside A := A.common_left B p.value u p.inside

theorem right : p.C.Inside B := A.common_right B p.value

theorem independent : p.C.Independent :=
  A.common_independent B p.value u p.inside p.full

def take (z : GeneratorCoset (A.Product B)) : GeneratorCoset p.C.group :=
  (A.extract B p.value u p.inside (some z)).getD ⟨[],1⟩

theorem extract_take (z : GeneratorCoset (A.Product B)) :
    A.extract B p.value u p.inside (some z) = some (p.take z) := rfl

theorem take_length (z : GeneratorCoset (A.Product B)) :
    (p.take z).generators.length ≤ (s+n)^2 :=
  A.extract_short B p.value u p.inside (some z) _ (p.extract_take z)

theorem take_exact (z : GeneratorCoset (A.Product B)) (hz : z.solutions ⊆ p.value.solutions) :
    (p.take z).solutions = A.put B p.value u p.inside ⁻¹' z.solutions := by
  have h := A.extract_exact B p.value u p.inside (some z) hz
  rw [p.extract_take] at h
  exact h

end Packet

structure Ready (A B : x.Side) (u : Perm n) where
  packet : A.Packet B u
  first : GeneratorCoset packet.C.group
  second : GeneratorCoset packet.C.group
  first_length : first.generators.length ≤ (s+n)^2
  second_length : second.generators.length ≤ (s+n)^2

def Packet.ready (p : A.Packet B u) (a b : GeneratorCoset (A.Product B)) : A.Ready B u :=
  ⟨p,p.take a,p.take b,p.take_length a,p.take_length b⟩

namespace Join

variable [Finite G] {Φ : ℝ} (J : A.Join B Φ)

structure Correct (l : A.Ready B u) : Prop where
  fixed : J.Fixed l.packet.value u
  first : l.first.solutions = J.firstShift l.packet.value u l.packet.inside
  second : l.second.solutions = J.secondShift l.packet.value

def Concludes : Option (A.Ready B u) → Prop
  | none => J.expanded u = ∅
  | some l => J.Correct l

end Join

end GI.Faithful.Linked.Presented.Side
