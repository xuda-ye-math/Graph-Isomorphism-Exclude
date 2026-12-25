module

public import GIE.Integration.Subsets
public import GIE.Groups.Parse

@[expose] public section

/-! # First-success cost for every legal graph pair -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open GIE.Groups GIE.Labels

def Adaptive (p : RAM.Program) (a c : ℕ) (rate : ℕ → ℕ) :=
  ∀ u : Groups.Input, GIE.FullAnswers p u.G u.H u.word
    (2^(a * rate u.packet.b) * (u.order+2)^c)

def factor (L : Port) (b : ℕ) :=
  (Nat.clog 2 (max (Trees.degree b) (L.price b) + 2))^2

theorem word_size (u : Groups.Input) : u.word.length + 2 ≤ (u.order + 2)^6 := by
  have h : PairEncoding u.G u.H u.word := ⟨u.x,u.y,u.first,u.second,rfl⟩
  have e := h.length_le (n := u.order) (le_max_left ..) (le_max_right ..)
  have v : (u.order+2)^6 = 4 * (u.order+1)^3 + 2 +
      (u.order^6 + 12*u.order^5 + 60*u.order^4 + 156*u.order^3 +
        228*u.order^2 + 180*u.order + 58) := by ring
  omega

theorem adaptive_of_cfsg (classification : GI.CFSG) (L : Port) :
    ∃ (p : RAM.Program) (a c : ℕ), Adaptive p a c (factor L) := by
  obtain ⟨R,h⟩ := subsets_service classification
  obtain ⟨⟨S⟩,_⟩ := backends classification
  obtain ⟨p,a,c,run⟩ := standalone (N := fun u : Groups.Input => u.word.length)
    (d := Groups.Input.parameter L) (x := Groups.Input.word) (y := fun u => u.packet.result)
    (k := 0) (Groups.Input.program L R S h) (fun _ => le_rfl)
  refine ⟨p,a,6*c,?_⟩
  intro u
  refine ⟨u.packet.output,u.valid,(run u).mono ?_⟩
  rw [Nat.pow_mul (u.order+2) 6 c]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (word_size u) c)

theorem Adaptive.change {p : RAM.Program} {a c k : ℕ} {r s : ℕ → ℕ}
    (h : Adaptive p a c r) (f : ∀ b, 2 ≤ b → r b ≤ k * s b) :
    Adaptive p (a*k) c s := by
  intro u
  obtain ⟨v,e,t⟩ := h u
  refine ⟨v,e,t.mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left a (f _ u.packet.lo)

theorem first_adaptive (classification : GI.CFSG) :
    ∃ (p : RAM.Program) (a c : ℕ), Adaptive p a c (fun b => b*Nat.clog 2 (b+2)) := by
  obtain ⟨p,a,c,t⟩ := adaptive_of_cfsg classification firstPort
  exact ⟨p,a*25,c,t.change fun _ h => Threshold.slow_limit h⟩

end GIE
