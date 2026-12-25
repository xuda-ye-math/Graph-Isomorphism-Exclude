module

public import Isomorphism.First.Quartic.Projection.Inflation.Affine.Complete

@[expose] public section

/-!
# Explicit bit cost for one affine singleton

The fixed index exponent determines the two constants in the final
exponents. All valid jobs use the same program. The computation returns
a paired coset whose solution set is the required single-position
constraint and whose generator count is quadratic in the paired degree.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Affine

open GI.Faithful GI.Faithful.Layer GI.Vector.Affine GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (capacity)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Call.v

variable {i k b : ℕ}

namespace Valid

variable (D : ∀ d, Procedures d i) (ha : ∀ d, (D d).solver.Priced b) (z : Valid i)

def answer := (Inflated.leaves z.t z.h.1.1.1 z.he z.B z.U z.hb (v := z.v)
    (D z.d).solver (ha z.d) z.j z.a z.e z.hl).data.answer

theorem solutions : answers (z.answer D ha) =
    GI.Position.Equalizer.constrained (z.t.quotient z.B) {z.j} z.a :=
  (Inflated.leaves z.t z.h.1.1.1 z.he z.B z.U z.hb (v := z.v)
    (D z.d).solver (ha z.d) z.j z.a z.e z.hl).exact

theorem short (w : GeneratorCoset (z.t.Source × z.t.Source))
    (hw : z.answer D ha = some w) :
    w.generators.length ≤ (z.t.points + z.t.points)^2 := by
  let r := ((D z.d).solver.run z.N z.x z.fits).1
  change r.answer.map (fun a => ⟨a.generators.map (listGroup z.a.generators).subtype,
    a.rep.val * z.a.rep⟩) = some w at hw
  obtain ⟨a,he,rfl⟩ := Option.map_eq_some_iff.mp hw
  have hl := r.short a he
  rw [Nat.card_eq_fintype_card,z.view.size] at hl
  change (a.generators.map _).length ≤ _
  erw [List.length_map,sq]
  exact hl

theorem cost (C q : ℕ) :
    C*z.cap^q = C*2^((i+5)*q*z.d^4)*z.N^(26*((i+5)*q)) := by
  rw [cap,capacity,GI.Quartic.Inflation.base,GI.Quartic.workScale,← pow_mul,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm (z.d^4),← Nat.mul_assoc]

end Valid

variable (L : ∀ d, LinearSolver d i) (s : Nonprincipal.Semantic i)
    (hL : ∀ d, (L d).Priced b) (hp : LinearRoutine L) (hs : s.backend.routine)

include hp hs in
theorem quartic :
    ∃ (p : Program) (C a q : ℕ), ∀ z : Valid i,
      let out := z.answer (policy L s) (policy_priced L s hL)
      answers out = GI.Position.Equalizer.constrained (z.t.quotient z.B) {z.j} z.a ∧
      (∀ w, out = some w → w.generators.length ≤ (z.t.points + z.t.points)^2) ∧
      ∀ r : State, r.reg 26 = Codec.nat.put z.d → Clean k r →
        RunsTo p (r.set 0 z.input)
          (r.set 0 (ShortRead.Pullback.reply (Wreath.square z.t.faithful) out))
          (C*2^(a*z.d^4)*z.N^q) := by
  obtain ⟨p,C,t,run⟩ := uniform (k := k) L s hL hp hs GI.RAM.Quartic.Nonunit.twisted
  refine ⟨p,C,(i+5)*t,26*((i+5)*t),?_⟩
  intro z
  refine ⟨z.solutions _ _,z.short _ _,?_⟩
  intro r hd hc
  have h := run z r hd hc
  rw [z.cost] at h
  exact h

end GI.RAM.QuarticProjection.Inflation.Affine
