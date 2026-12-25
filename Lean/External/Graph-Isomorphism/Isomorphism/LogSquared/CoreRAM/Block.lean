module

public import Isomorphism.LogSquared.CoreRAM.Expand

@[expose] public section

/-!
# Compiling a payload transformation with no supplied work word
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels

universe u
variable {ι : Type u} (d : ι → ℕ) (q y : ι → Bits)

/-- All registers below the scratch area except the destination are restored.
Only registers 2, 3 and 4 must be empty in that region. -/
def Block : Prop :=
  ∃ (P : ℕ → Program) (a b : ℕ), ∀ k i (s : State), high k s →
    s.reg 2 = [] → s.reg 3 = [] → s.reg 4 = [] →
    RunsTo (P k) (s.set 0 (header (d i) (q i))) (s.set 0 (y i))
      (LogSquaredBudget a b (q i).length (d i))

theorem compile (h : Transform (fun i => expanded (d i) (q i)) y) :
    Block d q y := by
  obtain ⟨p,A,b,hp⟩ := Transform.program (x := fun i => header (d i) (q i))
    (y := fun i => exponent (d i) (q i)) (fun e hw => prepare d q e hw)
  obtain ⟨r,B,e,hr⟩ := Transform.program (x := fun i => expanded (d i) (q i)) (y := y) h
  obtain ⟨a,t,hfee⟩ := envelope A b B e
  refine ⟨fun k => (p k).seq (Cap.power.seq (r k)),a+0,t+2+1,?_⟩
  intro k i s hs h₂ h₃ h₄
  have mid := Cap.power_run ((Scales.mk (d i)).r ^ 2) (header (d i) (q i))
    (s.set 0 (exponent (d i) (q i))) (State.set_here ..) h₂ h₃ h₄
  rw [State.set_set] at mid
  have run := (hp k i s hs).seq (mid.seq (hr k i s hs))
  refine run.mono ?_
  simp only [expanded,header,List.length_append,Codec.nat_length]
  have u (x y z : ℕ) : 1+x+(1+y+z) ≤ x+(y+z)+2 := by omega
  exact (u _ _ _).trans (LogSquaredBudget.sum (hfee (d i) (q i).length)
    (LogSquaredBudget.constant 2 _ _))

end GI.LogSquared.CoreRAM
end
