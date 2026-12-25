module

public import Isomorphism.First.Quartic.Ordinary.RowDialogue.Local

@[expose] public section

/-!
# One polynomial for the entire dialogue

The comparison and the exit routines have their own fees. Two further
polynomials bound the root word and actual exit responses. Composing
the two local passes with these bounds and charging both fees produces a
single pair of numerical constants. The construction takes place before
the degree and the input size are supplied.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.Quartic.Large.Replay

theorem routine_poly (v : Routine) : Poly v.fee :=
  ⟨v.A,v.b,fun n => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)⟩

theorem monomial {f : ℕ → ℕ} (h : Poly f) :
    ∃ a b, ∀ N, 1 ≤ N → f N ≤ a*N^b := by
  obtain ⟨a,b,hb⟩ := h
  refine ⟨a*2^b,b,fun N hN => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (hb N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

structure Costs where
  start : Routine
  exit : Routine
  root : ℕ → ℕ
  reply : ℕ → ℕ
  root_poly : Poly root
  reply_poly : Poly reply

namespace Costs

variable (c : Costs) (s : Script)

def base (N : ℕ) := N + (2*c.start.fee N + 2 + c.root N) + c.reply N
def total (N : ℕ) := c.start.fee N + c.exit.fee N + s.allowance (c.base N)

theorem base_poly : Poly c.base :=
  (Poly.input.add ((((Poly.const 2).mul (routine_poly c.start)).add
    (Poly.const 2)).add c.root_poly)).add c.reply_poly

theorem total_poly : Poly (c.total s) :=
  ((routine_poly c.start).add (routine_poly c.exit)).add (s.poly.comp c.base_poly)

def engine : Engine :=
  let h := monomial (c.total_poly s)
  s.engine c.start.code h.choose h.choose_spec.choose

theorem covers {N : ℕ} (hN : 1 ≤ N) : c.total s N ≤ (c.engine s).bound N :=
  (monomial (c.total_poly s)).choose_spec.choose_spec N hN

theorem initial {N : ℕ} (hN : 1 ≤ N) : c.start.fee N ≤ (c.engine s).bound N :=
  (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans (c.covers s hN)

theorem exits {N : ℕ} (hN : 1 ≤ N) : c.exit.fee N ≤ (c.engine s).bound N :=
  (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)).trans (c.covers s hN)

variable {s}

theorem prepared {A I : Type} {D : Dialogue A I} {k d N : ℕ}
    (h : s.Correct D k d) (z : Option A) (hN : Capacity d N)
    (hr : D.root.length ≤ c.root N)
    (hi : (D.state z).length ≤ c.start.fee N)
    (hq : ∀ i ∈ D.path z, (D.response i).length ≤ c.reply N) :
    D.Prepared z (c.engine s) k d N := by
  have ht := c.covers s ((by decide : 1 ≤ 2).trans hN.two)
  have hb : s.allowance (c.base N) ≤ (c.engine s).bound N :=
    (Nat.le_add_left _ _).trans ht
  have hc : N ≤ c.base N := by unfold base; omega
  refine h.prepare z (hN.mono hc) ?_ ?_ _ _ _ hb
  · rw [Dialogue.stored,record_length,base]
    omega
  intro i hh
  exact (hq i hh).trans (Nat.le_add_left _ _)

end Costs
end GI.Quartic.OrdinaryRAM.Regular.Comparison

