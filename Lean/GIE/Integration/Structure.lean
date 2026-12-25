module

public import GIE.Integration.Adaptive

@[expose] public section

/-! # Separating the two graph estimates from all algorithmic work -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GI.LogSquared.Feedback GI.RAM.First.Quartic.Inflation
open GIE.Machine

open GIE.Trees

def BoundaryEstimate (b : ℕ → ℕ) : Prop := ∀ h, 3 ≤ h → BoundaryBound h (b h) (degree (b h))
def SeedEstimate (b : ℕ → ℕ) : Prop := ∀ h, 3 ≤ h → SeedClass h (degree (b h))

def ByRate (p : RAM.Program) (a c : ℕ) (rate : ℕ → ℕ) :=
  ∀ (n h r s : ℕ) (G : SimpleGraph (Fin r)) (H : SimpleGraph (Fin s)) (input : Bits),
    3 ≤ h → r ≤ n → s ≤ n →
    ExcludesCliqueSubdivision G h → ExcludesCliqueSubdivision H h →
    PairEncoding G H input → GIE.FullAnswers p G H input
      (2^(a * rate h) * (n+2)^c)

theorem Adaptive.apply {p : RAM.Program} {a c k : ℕ} {r s : ℕ → ℕ} {b : ℕ → ℕ}
    (t : Adaptive p a c r) (lo : ∀ h, 3 ≤ h → 2 ≤ b h)
    (boundary : BoundaryEstimate b) (seed : SeedEstimate b)
    (price : ∀ h, 3 ≤ h → ∀ w, 2 ≤ w → w ≤ b h → r w ≤ k*s h) :
    ByRate p (a*k) c s := by
  intro n h u v G H input hh hu hv eg eh enc
  obtain ⟨x,y,hx,hy,rfl⟩ := enc
  let q : Groups.Input := ⟨u,v,G,H,x,y,hx,hy⟩
  have d := q.width (h := h) ⟨eg,eh⟩ (lo h hh) (boundary h hh) (seed h hh)
  obtain ⟨z,e,tz⟩ := t q
  refine ⟨z,e,tz.mono (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ?_)
    (Nat.pow_le_pow_left (Nat.add_le_add_right (show q.order ≤ n from max_le hu hv) 2) c))⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left a (price h hh _ q.packet.lo d)

theorem linear_padding {C h w : ℕ} (u : w ≤ C*h) : w+2 ≤ (h+2)^(C+1) := by
  rw [pow_succ]
  have d : C+1 ≤ (h+2)^C := (Nat.lt_two_pow_self (n := C)).trans_le
    (Nat.pow_le_pow_left (by omega) _)
  apply le_trans _ (Nat.mul_le_mul_right _ d)
  rw [Nat.add_mul,Nat.mul_add,one_mul]
  omega

def FirstBound (p : RAM.Program) (a c : ℕ) :=
  ByRate p a c (fun h => h*Nat.clog 2 (h+2))

theorem first_exclusion (classification : GI.CFSG) {b : ℕ → ℕ} {C : ℕ}
    (linear : ∀ h, 3 ≤ h → 2 ≤ b h ∧ b h ≤ C*h)
    (boundary : BoundaryEstimate b) (seed : SeedEstimate b) :
    ∃ (p : RAM.Program) (a c : ℕ), FirstBound p a c := by
  obtain ⟨p,a,c,t⟩ := first_adaptive classification
  refine ⟨p,a*(C*(C+1)),c,t.apply (fun h e => (linear h e).1) boundary seed ?_⟩
  intro h hh w _ d
  have e := d.trans (linear h hh).2
  have q := Threshold.clog_power h (C+1) w (linear_padding e)
  exact (Nat.mul_le_mul e q).trans_eq (by ring)

theorem sharp_exclusion {b : ℕ → ℕ} {C : ℕ}
    (algorithm : ∃ (p : RAM.Program) (a c : ℕ),
      Adaptive p a c (fun w => (Nat.clog 2 (w+2))^2))
    (poly : ∀ h, 3 ≤ h → 2 ≤ b h ∧ b h+2 ≤ (h+2)^C)
    (boundary : BoundaryEstimate b) (seed : SeedEstimate b) :
    UniformExclusion := by
  obtain ⟨p,a,c,t⟩ := algorithm
  refine ⟨p,a*C^2,c,t.apply (s := fun h => (Nat.clog 2 (h+2))^2)
    (fun h e => (poly h e).1) boundary seed ?_⟩
  intro h hh w _ d
  have q := Threshold.clog_power h C w ((Nat.add_le_add_right d 2).trans (poly h hh).2)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left q 2

end GIE
