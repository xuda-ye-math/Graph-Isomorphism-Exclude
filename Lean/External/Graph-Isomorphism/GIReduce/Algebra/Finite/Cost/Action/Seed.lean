module

public import GIReduce.Algebra.Finite.Cost.Action.Evaluate
public import GIReduce.Algebra.Finite.Cost.Action.Inverse

@[expose] public section

/-!
# Loading the forward matrices of the generators

The loader is given only the degree and the forward matrices. Its
validity proof follows from the faithful permutation representation.
-/

namespace GI.FiniteAlgebra.ActionProgram

open Duplex Module
open Arithmetic (Square Exact runExact prepare prepare_spec productUnits)

variable {F G V X : Type*} [Field F] [DecidableEq F] {n : ℕ}

def Valid (d : ℕ) (ps : List (G × Square F n)) :=
  ∀ z ∈ ps, z.2^d.factorial = 1

def load (d : ℕ) : ∀ ps : List (G × Square F n), Valid d ps →
    Query (Exact F) (List (G × (Square F n)ˣ))
  | [],_ => .done []
  | z::ps,h =>
    (prepare d z.2 (h z List.mem_cons_self)).bind fun u =>
    (load d ps (fun x hx => h x (List.mem_cons_of_mem _ hx))).bind fun ys =>
      .done ((z.1,u)::ys)

def loadUnits (d a n : ℕ) := a*(d*d*productUnits n)

variable [Group G] [AddCommGroup V] [Module F V] (b : Basis (Fin n) F V)
    (ρ : LinearRight F G V) [Fintype X] (π : RightAction G X)
    (hf : Function.Injective π.toPerm) (s : List G)

def input := s.map fun g => (g,matrix b ρ g)

include hf in
omit [DecidableEq F] in
theorem valid : Valid (Fintype.card X) (input b ρ s) := by
  intro z hz
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hz
  have he := Transport.pow_bound π hf (image b ρ) g
  have hi : ((image b ρ) g)⁻¹ ^ (Fintype.card X).factorial = 1 := by
    rw [inv_pow,he,inv_one]
  exact (Units.val_pow_eq_pow_val ((image b ρ) g)⁻¹ (Fintype.card X).factorial).symm.trans (congrArg Units.val hi)

theorem load_spec {d : ℕ} (h : Valid d (input b ρ s)) :
    Uses (runExact F) (load d (input b ρ s) h) (graph s (image b ρ))
      (loadUnits d s.length n) := by
  induction s with
  | nil => exact Uses.ret _ _ _
  | cons g s ih =>
    unfold loadUnits
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (s.length * _)]
    refine (prepare_spec d _ (h _ List.mem_cons_self) (image b ρ g) rfl).bind ?_
    exact (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))).thenRet
      (fun ys => (g,image b ρ g)::ys)

end GI.FiniteAlgebra.ActionProgram
