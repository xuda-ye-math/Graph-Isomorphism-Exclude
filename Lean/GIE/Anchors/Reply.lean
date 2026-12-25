module

public import GIE.Anchors.Trials
public import GIE.Groups.Parse

@[expose] public section

/-! # One-sided spanning promises and independent group outputs -/

noncomputable section
namespace GIE.Anchors

open GI Equiv GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation
open GIE.Closure GIE.Boundary GIE.Machine

namespace Pair
variable (u : Pair) (S : CoprimeSolver)

def witness := (u.answer S).map GeneratorCoset.rep
def generators := Solvable.generators (u.answer S)

theorem valid (h : Spans u.G u.t u.k) : GIE.Correct u.G u.H (u.witness S) := by
  obtain ⟨a,b⟩ := (u.fiber S h).witness
  unfold witness
  cases e : u.answer S with
  | none =>
    have m : ¬ (Iso u.G u.H).Nonempty := b.mp e
    rintro ⟨f⟩
    exact m ⟨f.toEquiv,fun _ _ => f.map_rel_iff.symm⟩
  | some z => exact a z e

theorem group (h : Spans u.G u.t u.k) (e : u.H = u.G) :
    GeneratesAut u.G (u.generators S) := by
  have z : 1 ∈ Iso u.G u.H := by rw [e]; exact fun _ _ => Iff.rfl
  obtain ⟨a,b⟩ := (u.fiber S h).stabilizer z
  refine ⟨a.trans ?_,fun g => (b g).trans ?_⟩
  · rw [sq]
    exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  · rw [e]; rfl

end Pair

structure Problem where
  data : Groups.Input
  t : ℕ
  k : ℕ
  bound : 5 ≤ t

namespace Problem
variable (q : Problem) (S : CoprimeSolver)

def left : Pair := ⟨q.data.r,q.data.G,q.data.G,q.t,q.bound,q.k⟩
def right : Pair := ⟨q.data.s,q.data.H,q.data.H,q.t,q.bound,q.k⟩
abbrev equal := q.data.r = q.data.s

def across (e : q.equal) : Pair :=
  ⟨q.data.r,q.data.G,cast (congrArg Search.Graph e.symm) q.data.H,q.t,q.bound,q.k⟩

def witness : Option (Fin q.data.r ≃ Fin q.data.s) :=
  if e : q.equal then cast (congrArg (fun s => Option (Fin q.data.r ≃ Fin s)) e)
    ((q.across e).witness S) else none

def answer : GIE.FullReply q.data.r q.data.s :=
  (q.witness S,q.left.generators S,q.right.generators S)

theorem accepts (h : Spans q.data.G q.t q.k) :
    GIE.Correct q.data.G q.data.H (q.witness S) := by
  by_cases e : q.equal
  · rcases q with ⟨⟨r,s,G,H,x,y,hx,hy⟩,t,k,b⟩
    change r = s at e
    subst s
    rw [witness,dite_eq_left (show r = r from rfl)]
    exact Pair.valid ⟨r,G,H,t,b,k⟩ S h
  · rw [witness,dite_eq_right e]
    exact correct_unequal e

theorem first (h : Spans q.data.G q.t q.k) :
    GeneratesAut q.data.G (q.answer S).2.1 := q.left.group S h rfl

theorem second (h : Spans q.data.H q.t q.k) :
    GeneratesAut q.data.H (q.answer S).2.2 := q.right.group S h rfl

theorem valid (h : Spans q.data.G q.t q.k) (v : Spans q.data.H q.t q.k) :
    GIE.FullCorrect q.data.G q.data.H (q.answer S) :=
  ⟨q.accepts S h,q.first S h,q.second S v⟩

end Problem

/-- The witness and the first generating set describe the complete coset,
including when the second graph has no given spanning tuple. -/
def Describes {r s : ℕ} (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s))
    (z : GIE.FullReply r s) : Prop :=
  ∀ f : Fin r ≃ Fin s, GIE.Correct G H (some f) ↔
    ∃ g, z.1 = some g ∧ ∃ a ∈ listGroup z.2.1, f = a.trans g

theorem describes {r s : ℕ} {G : SimpleGraph (Fin r)} {H : SimpleGraph (Fin s)}
    {z : GIE.FullReply r s} (v : GIE.Correct G H z.1) (h : GeneratesAut G z.2.1) :
    Describes G H z := by
  intro f
  constructor
  · intro hf
    cases e : z.1 with
    | none =>
      rw [e] at v
      exact (v ⟨{toEquiv := f,map_rel_iff' := (hf _ _).symm}⟩).elim
    | some g =>
      rw [e] at v
      refine ⟨g,rfl,f.trans g.symm,(h.2 _).mpr ?_,by ext i; simp⟩
      intro i j
      exact (hf i j).trans (by simpa using
        (v (g.symm (f i)) (g.symm (f j))).symm)
  · rintro ⟨g,e,a,ha,rfl⟩ i j
    rw [e] at v
    exact ((h.2 _).mp ha i j).trans (v _ _)

end GIE.Anchors
