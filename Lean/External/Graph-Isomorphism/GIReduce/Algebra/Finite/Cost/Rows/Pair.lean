module

public import GIReduce.Algebra.Finite.Cost.Rows.Equations

@[expose] public section

/-!
# Combining two spaces of row operations

A program solving equations on an operator space can evaluate each
operator on a vector, then use elimination on the vector space.
Embedding either operation set preserves all requests individually.
-/

namespace GI.FiniteAlgebra.RowProgram

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}
    [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

def Both : Op K V ⊕ Op K W → Type (max u v w)
  | .inl q => ULift.{w} (Reply q)
  | .inr q => ULift.{v} (Reply q)

def pair : ∀ q : Op K V ⊕ Op K W, Both q
  | .inl q => ⟨service q⟩
  | .inr q => ⟨service q⟩

def left : Port K V (pair (K := K) (V := V) (W := W)) where
  send q := .ask (.inl q) fun a => .done a.down
  run _ := rfl
  one _ := rfl

def right : Port K W (pair (K := K) (V := V) (W := W)) where
  send q := .ask (.inr q) fun a => .done a.down
  run _ := rfl
  one _ := rfl

namespace Port

variable {Q : Type*} {R : Q → Type*} {dst : ∀ q, R q}
    (L : Port K V dst) {α : Type*} (t : Plan K V α)

def forward : Query R α := t.substitute L.send

theorem induced : Query.induced L.send dst = service := funext L.run

theorem forward_run : (L.forward t).run dst = t.run service := by
  rw [forward,Query.run_substitute,L.induced]

theorem forward_units : ((L.forward t).requests dst).length = units t := by
  rw [forward,Query.requests_substitute,L.induced,units,List.length_flatMap]
  simp [L.one]

end Port
end GI.FiniteAlgebra.RowProgram
