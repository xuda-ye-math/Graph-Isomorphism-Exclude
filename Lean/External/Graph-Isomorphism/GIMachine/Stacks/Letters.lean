module

public import GIMachine.Stacks.External
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# Finite sets containing all letters written by a machine

Only the input alphabet of a Mathlib finite stack machine is required
to be finite. A push instruction evaluates a function on the finite
state. Union over the syntax and the labels therefore gives a finite
family of additional letters.
-/

noncomputable section

namespace GI.RAM.Stacks

namespace FiniteLetters

open Turing

variable {K Λ σ : Type} {Γ : K → Type}

def pushes : TM2.Stmt Γ Λ σ → Set (Sigma Γ)
  | .push k f q => Set.range (fun v => Sigma.mk k (f v)) ∪ pushes q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q r => pushes q ∪ pushes r
  | .goto _ | .halt => ∅

theorem finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushes q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih jh => exact ih.union jh
  | goto _ | halt => exact Set.finite_empty

variable (S : Set (Sigma Γ))

abbrev Letters (k : K) := {a : Γ k // Sigma.mk k a ∈ S}

def project (k : K) : Letters S k → Γ k := Subtype.val

theorem finite_letters (h : S.Finite) (k : K) : Finite (Letters S k) := by
  let _ := h.fintype
  refine Finite.of_injective (fun x : Letters S k => (⟨⟨k,x.val⟩,x.property⟩ : S)) ?_
  intro x y e
  exact Subtype.ext (sigma_mk_injective (congrArg Subtype.val e))

def narrow : (q : TM2.Stmt Γ Λ σ) → pushes q ⊆ S → TM2.Stmt (Letters S) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v,h (Or.inl ⟨v,rfl⟩)⟩)
      (narrow q fun _ hx => h (Or.inr hx))
  | .peek k f q, h => .peek k (fun v y => f v (y.map (project S k))) (narrow q h)
  | .pop k f q, h => .pop k (fun v y => f v (y.map (project S k))) (narrow q h)
  | .load f q, h => .load f (narrow q h)
  | .branch f q r, h => .branch f (narrow q fun _ hx => h (Or.inl hx))
      (narrow r fun _ hx => h (Or.inr hx))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

end FiniteLetters

end GI.RAM.Stacks
