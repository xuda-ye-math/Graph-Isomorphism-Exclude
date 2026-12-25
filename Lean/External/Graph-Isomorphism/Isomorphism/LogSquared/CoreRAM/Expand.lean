module

public import GITheory.Bound.LogSquared.Arithmetic
public import GITheory.Bound.Cost.Scale
public import GIMachine.First.Cap.Log
public import GIMachine.First.Cap.Power
public import GIMachine.First.Labels.Transform

@[expose] public section

/-!
# Producing the request scale from the degree header

The degree and the original payload are kept under the exponent.
Expanding the latter into a unary work word costs a polynomial in
the request scale itself. The payload length need not bound the degree.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.CoreRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels

def header (d : ℕ) (q : Bits) := Codec.nat.put d ++ q

def expanded (d : ℕ) (q : Bits) := header (Scales.mk d).P (header d q)

def exponent (d : ℕ) (q : Bits) := header ((Scales.mk d).r ^ 2) (header d q)

universe u
variable {ι : Type u} (d : ι → ℕ) (q : ι → Bits)

theorem prepare : Transform (fun i => header (d i) (q i)) (fun i => exponent (d i) (q i)) := by
  intro α Γ e hw
  have hd := (readNat (n := fun i => d (e i)) (x := fun i => q (e i)) hw).1
  exact (Cap.square hd).put.append hw

theorem envelope (A b B e : ℕ) :
    ∃ a t, ∀ d n : ℕ,
      A * (d+1+n+1)^b + (32 * ((Scales.mk d).P+1)^2 +
        B * ((Scales.mk d).P+1+(d+1+n)+1)^e) ≤ LogSquaredBudget a t n d := by
  refine ⟨(0+(1+0)*b)+((0+(1+0)*2)+(0+(1+(1+0))*e)),
    (A+(0+1+1)*b)+((32+(0+1+1)*2)+(B+(0+(0+1+1)+1)*e)+1)+1,fun d n => ?_⟩
  have hp : (Scales.mk d).P ≤ LogSquaredBudget 1 0 n d := by
    rw [LogSquaredBudget.scale,pow_one,pow_zero,mul_one]
  have hd : d + 2 ≤ (Scales.mk d).P := (Scales.mk d).degree_le_P
  have hn : n+2 ≤ LogSquaredBudget 0 1 n d := by
    rw [LogSquaredBudget.scale,pow_zero,pow_one,one_mul]
  have h₁ := LogSquaredBudget.sum hp hn
  have h₂ := LogSquaredBudget.sum hp h₁
  have u : d+1+n+1 ≤ (Scales.mk d).P + (n+2) := by omega
  have v : (Scales.mk d).P+1 ≤ (Scales.mk d).P + (n+2) := by omega
  have w : (Scales.mk d).P+1+(d+1+n)+1 ≤ (Scales.mk d).P + ((Scales.mk d).P+(n+2)) := by omega
  exact LogSquaredBudget.sum
    (LogSquaredBudget.product (LogSquaredBudget.constant A n d)
      (LogSquaredBudget.power (u.trans h₁) b))
    (LogSquaredBudget.sum
      (LogSquaredBudget.product (LogSquaredBudget.constant 32 n d)
        (LogSquaredBudget.power (v.trans h₁) 2))
      (LogSquaredBudget.product (LogSquaredBudget.constant B n d)
        (LogSquaredBudget.power (w.trans h₂) e)))

end GI.LogSquared.CoreRAM
end
