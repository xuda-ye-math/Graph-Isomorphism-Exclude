module

public import Isomorphism.Enumeration.Tables.Complete
public import Isomorphism.Quartic.Graph.Kernel

@[expose] public section

/-!
# One enumeration program from the paired intersection routine

The controller, the adjusted table, the orbit kernel and all register
changes are fixed before the degree or graphs are given. The simple
factor hypothesis certifies the enumeration cutoff and is absent from
the program. The remaining subprogram operates on numbered pairs.
-/

noncomputable section

namespace GI.Enumeration.Table

open GI.Tables GI.Graph.FirstPlans GI.Graph.Rooted

def program (r : Rates) (k : ℕ) (hk : 40 + max 25 (Transitive.width r) ≤ k)
    (sub : RAM.Program) : RAM.Program :=
  graphProgram (GI.Quartic.Table.pairedProgram
    (GI.Quartic.Table.kernelCode k (PreparedBlock.program 40 r (prepared 40 k r hk).code)) sub)

section

variable (main : GI.CFSG.Factors) (r : Rates) {k : ℕ}
    (hk : 40 + max 25 (Transitive.width r) ≤ k) (I : Intersections k)

def installed : PayloadImplementation (channel 40 le_rfl) :=
  let K := GI.Quartic.Table.kernel (k := k) (by omega) (primitive_correct main r)
    ((prepared 40 k r hk).adjusted main)
  rooted (payload (Fixed.Enumeration.prices r) (reduction_correct main r)
    (reduction_metered main r) (K.complete (reduction_correct main r)) I)

theorem installed_program :
    graphProgram (installed main r hk I).program = program r k hk I.program := by
  change graphProgram (GI.Quartic.Table.pairedProgram
    (GI.Quartic.Table.kernel (k := k) (by omega) (primitive_correct main r)
      ((prepared 40 k r hk).adjusted main)).code I.program) = _
  rw [GI.Quartic.Table.kernel_code]
  rfl

include main in
theorem witness :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers (program r k hk I.program) G H input (EnumerationBudget C a b n d) := by
  have h := linked (installed main r hk I)
  rw [installed_program] at h
  exact ⟨_, _, _, Nat.mul_pos (by unfold Graph.Controller.localCoefficient; omega)
    (Nat.pow_pos (by decide)), h⟩

include main hk I in
theorem uniform_of_intersections : UniformEnumerationGI := by
  obtain ⟨C, a, b, pos, run⟩ := witness main r hk I
  exact ⟨program r k hk I.program, C, a, b, pos, run⟩

end

/-- The initial rate annotations can be constant. All charges used in
the proof come from the implemented operations and their actual calls. -/
def zeroRates : Rates := ⟨⟨⟨0,0⟩,⟨0,0⟩,⟨0,0⟩⟩,⟨0,0⟩,0⟩

def reserve := 40 + max 25 (Transitive.width zeroRates)

def fixedProgram := program zeroRates reserve le_rfl

theorem fixed_witness (main : GI.CFSG.Factors) (I : Intersections reserve) :
    ∃ C a b : ℕ, 0 < C ∧
      ∀ (n d : ℕ) (G H : SimpleGraph (Fin n)) (input : Bits),
        DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
        Answers (fixedProgram I.program) G H input
          (C * 2 ^ (a * (d * Nat.clog 2 (d + 2))) * (n + 2) ^ b) :=
  witness main zeroRates le_rfl I

theorem uniform_of_fixed (main : GI.CFSG.Factors) (I : Intersections reserve) :
    UniformEnumerationGI :=
  uniform_of_intersections main zeroRates le_rfl I

end GI.Enumeration.Table

end

