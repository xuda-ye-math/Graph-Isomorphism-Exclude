module

public import Isomorphism.First.Quartic.Ordinary.LayerLoop.Held

@[expose] public section

/-!
# A single root budget for suspended tapes

The local polynomial is evaluated at a uniform bound on tape size plus
the caller's saved word. Composition changes only the numerical charge,
leaving the code, the register layout and the ordered calls unchanged.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

def Routine.rescale (r : Routine) (A b : ℕ) : Routine :=
  ⟨r.code,r.A*A^r.b,b*r.b⟩

theorem Routine.rescale_bound (r : Routine) {A b n N : ℕ} (h : n ≤ A*N^b) :
    r.fee n ≤ (r.rescale A b).fee N := by
  have e := Nat.mul_le_mul_left r.A (Nat.pow_le_pow_left h r.b)
  rw [Nat.mul_pow,← Nat.mul_assoc,← Nat.pow_mul] at e
  exact e

namespace Layers.Source

variable {ok : Source → Prop} (next : NextWide ok) (m A b : ℕ)

include next

theorem NextWide.compileBounded :
    ∃ r : Routine, ∀ x : Source, ok x → ∀ {X : Type*} (l : List X) (u v : X → Bits),
      l.map (fun q => (u q,v q)) = x.log → ∀ N limit, x.wideSize + limit ≤ A*N^b →
      ∀ w : Bits, w.length ≤ limit → ∃ n,
        Eval (schedule m x.d u v) r.code (held x.v w) (held x.answer w) l n ∧
        n ≤ r.fee N := by
  obtain ⟨r,run⟩ := next.compileHeld m
  refine ⟨r.rescale A b,?_⟩
  intro x hx X l u v hl N limit hN w hw
  obtain ⟨n,step,hn⟩ := run x hx l u v hl w
  exact ⟨n,step,hn.trans (r.rescale_bound ((Nat.add_le_add_left hw _).trans hN))⟩

universe u v

theorem NextWide.compileRun :
    ∃ r : Routine, ∀ x : Source, ok x →
    ∀ {B : Branch.{u,v,0}} {Q : Type} {R : Q → Type}
      (W : Wire B R) (P : B.Program R) (f : ∀ z, R z) (y : B.Node)
      (l : List (Wire.Label B Q y)),
      l.map (fun q => (W.ask y q,W.reply P f y q)) = x.log →
      ∀ N limit, x.wideSize + limit ≤ A*N^b →
        Run W P f y m x.d r.code x.v x.answer (l.filterMap Sum.getLeft?)
          (l.flatMap (Wire.requests P f y)) limit (r.fee N) := by
  obtain ⟨r,run⟩ := next.compileBounded m A b
  refine ⟨r,?_⟩
  intro x hx B Q R W P f y l hl N limit hN
  exact ⟨l,rfl,rfl,run x hx l (W.ask y) (W.reply P f y) hl N limit hN⟩

end Layers.Source
end GI.Quartic.OrdinaryRAM.Regular
