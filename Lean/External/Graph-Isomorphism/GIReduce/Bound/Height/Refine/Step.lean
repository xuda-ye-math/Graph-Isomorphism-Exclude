module

public import GIReduce.Bound.Height.Refine.Ready

@[expose] public section

/-!
# The result of one round of testing the two sides

The algorithm exits on an empty answer. Otherwise it checks
both paired cosets, enlarges each nonempty result and compares
its rank with the current rank. It restarts at the first strict
decrease. At equal rank both individual projections have stabilized.
-/

namespace GI.Faithful.Linked.Presented.Side

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {u : Perm n}

inductive Turn (A B : x.Side) (u : Perm n) where
  | reject
  | finish (l : A.Ready B u)
  | restart (p : A.Packet B u)

namespace Packet

variable (p : A.Packet B u)

def height := A.rank B p.value

def compare (a b : GeneratorCoset (A.Product B))
    (ha : a.solutions ⊆ A.equality B u) (hb : b.solutions ⊆ A.equality B u) : A.Turn B u :=
  let c := A.packet B u a ha
  let d := A.packet B u b hb
  if c.height < p.height then .restart c
  else if d.height < p.height then .restart d
  else .finish (p.ready a b)

variable [DecidableEq Q]

def turn : Answer (A.Product B) → Answer (A.Product B) → A.Turn B u
  | some a,some b =>
    if ha : A.pairCheck B u a = true then
      if hb : A.pairCheck B u b = true then
        p.compare a b ((A.pairCheck_iff B u a).mp ha) ((A.pairCheck_iff B u b).mp hb)
      else .reject
    else .reject
  | _,_ => .reject

theorem turn_eq (a b : GeneratorCoset (A.Product B))
    (ha : a.solutions ⊆ A.equality B u) (hb : b.solutions ⊆ A.equality B u) :
    p.turn (some a) (some b) = p.compare a b ha hb := by
  simp only [turn,dite_eq_left ((A.pairCheck_iff B u a).mpr ha),
    dite_eq_left ((A.pairCheck_iff B u b).mpr hb)]

end Packet

namespace Join

variable [Finite G] {Φ : ℝ} (J : A.Join B Φ) (p : A.Packet B u)

def Advances : A.Turn B u → Prop
  | .reject => J.expanded u = ∅
  | .finish l => J.Correct l
  | .restart q => J.expanded u ⊆ q.value.solutions ∧ q.height < p.height

theorem restricted (h : J.expanded u ⊆ p.value.solutions) :
    J.expanded u ⊆ J.firstSet p.value ∩ J.secondSet p.value :=
  fun _ hp => ⟨⟨h hp,hp.1⟩,h hp,hp.2.1⟩

theorem stable (h : J.expanded u ⊆ p.value.solutions)
    (a b : GeneratorCoset (A.Product B)) (ha : a.solutions = J.firstSet p.value)
    (hb : b.solutions = J.secondSet p.value)
    (hl : p.value.solutions ⊆ A.envelope B u a.solutions)
    (hr : p.value.solutions ⊆ A.envelope B u b.solutions) :
    J.Correct (p.ready a b) := by
  refine ⟨⟨h,ha ▸ hl,hb ▸ hr⟩,?_,?_⟩
  · exact (p.take_exact a (fun _ h => (ha ▸ h : _ ∈ J.firstSet p.value).1)).trans
      ((congrArg (Set.preimage (A.put B p.value u p.inside)) ha).trans
        (J.first_preimage p.value u p.inside))
  exact (p.take_exact b (fun _ h => (hb ▸ h : _ ∈ J.secondSet p.value).1)).trans
    ((congrArg (Set.preimage (A.put B p.value u p.inside)) hb).trans
      (J.second_preimage p.value u p.inside))

end Join

end GI.Faithful.Linked.Presented.Side
