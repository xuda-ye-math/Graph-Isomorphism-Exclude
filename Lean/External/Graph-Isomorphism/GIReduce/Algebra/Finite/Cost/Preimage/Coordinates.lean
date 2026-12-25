module

public import GIReduce.Algebra.Finite.Cost.Duplex
public import GIReduce.Algebra.Finite.Affine.Add
public import GIReduce.Algebra.Finite.Scalar.Carries

@[expose] public section

/-!
# Materializing coordinate vectors for an additive preimage

Ask once for the displacement on each supplied generator and once for
each coordinate of its displacement and of the target vector. In a
concrete implementation these answers can be stored as arrays.
-/

namespace GI.FiniteAlgebra.AdditiveProgram

open Transport

universe u v

inductive Op (G : Type u) (V : Type v) (e : ℕ)
  | value (g : G)
  | negative (x : V)
  | zero (x : V)
  | product (g h : G)
  | coord (x : V) (i : Fin e)

variable {G : Type u} {V : Type v} {e p : ℕ}

def Reply (p : ℕ) : Op G V e → Type (max u v)
  | .value .. | .negative .. => ULift.{u} V
  | .zero .. => ULift.{max u v} Bool
  | .product .. => ULift.{v} G
  | .coord .. => ULift.{max u v} (ZMod p)

abbrev Plan (G : Type u) (V : Type v) (e p : ℕ) :=
  Query (Reply (G := G) (V := V) (e := e) p)

def read (g : G) : Plan G V e p V := .ask (.value g) fun z => .done z.down
def neg (x : V) : Plan G V e p V := .ask (.negative x) fun z => .done z.down
def zero (x : V) : Plan G V e p Bool := .ask (.zero x) fun z => .done z.down
def product (g h : G) : Plan G V e p G := .ask (.product g h) fun z => .done z.down
def coord (x : V) (i : Fin e) : Plan G V e p (ZMod p) := .ask (.coord x i) fun z => .done z.down

def entries (x : V) : (n : ℕ) → (Fin n → Fin e) → Plan G V e p (Fin n → ZMod p)
  | 0,_ => .done Fin.elim0
  | n+1,t => (coord x (t 0)).bind fun a =>
    (entries x n (fun i => t i.succ)).bind fun l => .done (Fin.cons a l)

def vector (x : V) : Plan G V e p (VectorGroup e p) :=
  (entries x e id).bind fun t => .done (Multiplicative.ofAdd t)

def pairs : List G → Plan G V e p (List (G × VectorGroup e p))
  | [] => .done []
  | g::s => (pairs s).bind fun l => (read g).bind fun x =>
    (vector x).bind fun y => .done ((g,y)::l)

variable [Group G] [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]
    (a : Coordinates (ZMod p) V) (f : G → V)

def service : ∀ q : Op G V a.tests.length, Reply p q
  | .value g => ⟨f g⟩
  | .negative x => ⟨-x⟩
  | .zero x => let _ := a.decEq; ⟨decide (x = 0)⟩
  | .product g h => ⟨g*h⟩
  | .coord x i => ⟨a.tests.get i x⟩

theorem read_spec (g : G) : Duplex.Uses (service a f) (read g) (f g) 1 := ⟨rfl,le_rfl⟩

theorem coord_spec (x : V) (i : Fin a.tests.length) :
    Duplex.Uses (service a f) (coord x i) (a.tests.get i x) 1 := ⟨rfl,le_rfl⟩

theorem entries_spec (x : V) (n : ℕ) (t : Fin n → Fin a.tests.length) :
    Duplex.Uses (service a f) (entries x n t) (fun i => a.tests.get (t i) x) n := by
  induction n with
  | zero =>
    rw [entries]
    exact (Duplex.Uses.ret _ _ 0).replace (by funext i; exact Fin.elim0 i)
  | succ n ih =>
    rw [entries]
    refine Duplex.Uses.relax (a := 1+n) ?_ (Nat.add_comm 1 n).le
    refine (coord_spec a f _ _).bind ?_
    refine ((ih (fun i => t i.succ)).thenRet (fun l => (Fin.cons (a.tests.get (t 0) x) l : Fin (n+1) → ZMod p))).replace ?_
    funext i
    cases i using Fin.cases <;> simp

theorem vector_spec (x : V) :
    Duplex.Uses (service a f) (vector x) (probe a x) a.tests.length :=
  (entries_spec a f x _ id).thenRet Multiplicative.ofAdd

theorem pairs_spec (s : List G) :
    Duplex.Uses (service a f) (pairs s) (s.map fun g => (g,probe a (f g)))
      (s.length*(1+a.tests.length)) := by
  induction s with
  | nil => exact Duplex.Uses.ret _ _ _
  | cons g s ih =>
    rw [pairs,List.map_cons,List.length_cons,Nat.succ_mul]
    refine ih.bind ?_
    refine (read_spec a f g).bind ?_
    exact (vector_spec a f _).thenRet (fun y => (g,y)::s.map fun h => (h,probe a (f h)))

end GI.FiniteAlgebra.AdditiveProgram
