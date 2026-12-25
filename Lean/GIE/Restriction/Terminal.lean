module

public import GIE.Restriction.Seed

@[expose] public section

/-! # The last signature already sees the stable partition

On a nonempty set every equivalence relation has positive weight.
Thus the quadratic schedule leaves at least one round for reading
the final partition in the old-class block. -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Closure

namespace Scene

theorem stationary {n d : ℕ} (A : Scene n) (t : ℕ) (h : n*n = d+1) :
    A.partition t d = final A.color A.arc t A.seed := by
  let F := step A.arc t
  let R := start A.color A.seed
  have drop (P : Closure.Relation (Fin n)) (ne : F P ≠ P) : weight (F P) < weight P := by
    obtain ⟨x,y,hx,hy⟩ : ∃ x y, P x y ∧ ¬F P x y := by
      by_contra! hl
      exact ne (le_antisymm (step_le _ _ _) hl)
    exact strict (fun z => step_le A.arc t P z.1 z.2) (w := (x,y)) hx hy
  have lo : 0 < n := Nat.pos_of_ne_zero (fun e => by simp [e] at h)
  let x : Fin n := ⟨0,lo⟩
  have pos : 0 < weight (F (rounds F R d)) := by
    refine Nat.card_pos_iff.mpr ⟨⟨⟨(x,x),(A.equiv t (d+1)).refl x⟩⟩,inferInstance⟩
  have cap : weight R ≤ n*n := by
    simpa only [Nat.card_prod,Nat.card_fin] using
      (show weight R ≤ Nat.card (Fin n × Fin n) from Finite.card_subtype_le _)
  have e : F (rounds F R d) = rounds F R d := by
    by_contra ne
    have w := drop _ ne
    have u := (descent F weight drop R d).resolve_left ne
    omega
  rw [final,Nat.card_prod,Nat.card_fin,h,rounds]
  exact e.symm

def domain {n : ℕ} (A : Scene n) (t : ℕ) := cl A.color A.arc t A.seed

end Scene

namespace Expansion

variable {u : Expansion} (S : CoprimeSolver) {q : Maps u.n}

theorem preserves (hq : q ∈ Candidate.members (u.output S)) :
    Preserves q (final u.B.color u.B.arc u.t u.B.seed)
      (final u.A.color u.A.arc u.t u.A.seed) := by
  unfold output at hq
  cases e : u.n*u.n with
  | zero =>
    intro x
    have h := Nat.mul_pos (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt x.isLt)
    omega
  | succ d =>
    rw [e,state] at hq
    obtain ⟨p,_,w⟩ := (u.more d (u.state S d)).ancestor S hq
    have k := Scene.signature_back (A := u.A) (B := u.B) (p := p) (q := q)
      (d := d) (t := u.t) w
    rw [← u.A.stationary u.t e,← u.B.stationary u.t e]
    intro x y
    have b := (k y y).mpr ((u.B.equiv u.t d).refl y)
    exact (k x y).symm.trans
      ⟨fun a => (u.A.equiv u.t d).trans a ((u.A.equiv u.t d).symm b),
       fun a => (u.A.equiv u.t d).trans a b⟩

theorem restricts (hq : q ∈ Candidate.members (u.output S)) :
    (∀ i, u.B.domain u.t i ↔ u.A.domain u.t (q i)) ∧ u.Obeys q :=
  ⟨named q (preserves S hq), honors S _ hq⟩

end Expansion
end GIE.Lift
