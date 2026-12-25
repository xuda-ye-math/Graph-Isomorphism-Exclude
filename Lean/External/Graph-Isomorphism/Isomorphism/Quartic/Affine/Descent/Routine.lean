module

public import GIMachine.Quartic.Affine.Descent.Problem
public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Framed

@[expose] public section

/-!
# Uniform programs for affine descent

A family of semantic inputs may live in a larger universe than a word
formula. The range of its four visible fields suffices to extract one
program and one polynomial for the full family.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine Formula
open GI.RAM.QuarticProjection GI.RAM.QuarticProjection.Inflation.Linear

universe v w

def Routine {ι : Type v} (d C : ι → ℕ) (x y : ι → Bits) : Prop :=
  ∀ {α : Type} (e : α → ι) (k : ℕ), Flow k (d ∘ e) (C ∘ e) (x ∘ e) (y ∘ e)

namespace Routine

variable {ι : Type v} {κ : Type w} {d C : ι → ℕ} {x y : ι → Bits}

theorem pull (h : Routine d C x y) (f : κ → ι) :
    Routine (d ∘ f) (C ∘ f) (x ∘ f) (y ∘ f) :=
  fun e k => h (f ∘ e) k

theorem run (h : Routine d C x y) (k : ℕ) :
    ∃ (p : Program) (f : ℕ → ℕ), Poly f ∧
      ∀ a n, C a ≤ n → (x a).length ≤ n → ∀ s : State,
        s.reg 26 = Codec.nat.put (d a) → Clean k s →
        RunsTo p (s.set 0 (x a)) (s.set 0 (y a)) (f n) := by
  let pack := fun a => (d a,C a,x a,y a)
  let pick : Set.range pack → ι := fun v => v.property.choose
  obtain ⟨p,f,hf,hr⟩ := h pick k
  refine ⟨p,f,hf,?_⟩
  intro a
  let v : Set.range pack := ⟨pack a,a,rfl⟩
  have hv : pack (pick v) = pack a := v.property.choose_spec
  simp only [pack,Prod.mk.injEq] at hv
  have r := hr v
  simp only [Function.comp_apply,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2] at r
  exact r

end Routine

variable {i : ℕ} (D : ∀ d, Procedures d i)

def Selects := Routine (fun z : Positive i => z.d) (fun z => z.cap)
  (fun z => z.input) (Positive.selection D)

def Simple := Routine (fun z : Leaf i => z.d) (fun z => z.cap)
  (fun z => z.input) (Leaf.result D)

structure Solver (k i : ℕ) (D : ∀ d, Procedures d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ (z : Problem i) (hf : Inflated.AffineInput z.M i z.N) (s : State),
    s.reg 26 = Codec.nat.put z.d → Clean k s →
    RunsTo code (s.set 0 z.input) (s.set 0 (z.output D hf)) (C * z.cap ^ b)

end GI.RAM.First.Quartic.Inflation.Affine.Descent
