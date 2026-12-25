module

public import GIE.Integration.Parameters
public import GIE.Labels.Preliminary

@[expose] public section

/-! # The alternative list estimate in Proposition A.2 -/

noncomputable section
namespace GIE

open GI GI.LogSquared.Feedback GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation
open GIE.Parameters GIE.Machine GIE.Labels GIE.Labels.Preliminary
open scoped Classical

/-- The profile is evaluated only in the time bound. The program sees exactly
the same three unary parameters and graph pair as in the sharp estimate. -/
def PreliminaryBound {l : ℕ} (V : Solver) (R : CoprimeSolver) (S : Backend.Tables l)
    (p : RAM.Program) (a c : ℕ) : Prop :=
  ∀ q : Attempt,
    let m := Attempt.profile V.port R S q
    let bound := 2^(a * (q.rank + extra q.b m)) * (q.data.order+2)^c
    (q.ok → FullAnswers p q.data.G q.data.H q.input bound) ∧
    (¬ q.ok → RAM.RunsIn p q.input [] bound)

private theorem conversion (q : Attempt) (m a c : ℕ) :
    LogSquaredBudget a c q.size (max q.t (price q.b m)) ≤
      2^((a+c) * 9 * (q.rank + extra q.b m)) * (q.data.order+2)^(9*c) := by
  let s := 9 * (q.rank + extra q.b m)
  have le : q.rank ≤ s := by unfold s; omega
  have grow : q.size ≤ Anchors.space q.data.order s :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le))
  have hi : (Nat.clog 2 (max q.t (price q.b m)+2))^2 ≤ s := by
    apply (upper q.valid.fits m).trans
    unfold s Attempt.rank Anchors.score
    omega
  rw [Nat.mul_assoc (a+c) 9 _]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right grow 2) c)).trans
    (Anchors.convert a c hi)

/-- With any callable solver satisfying the preliminary list estimate,
charge the maximum of the actual calls, including the two group outputs. -/
theorem using_preliminary {l : ℕ} (V : Solver) (R : CoprimeSolver) (S : Backend.Tables l)
    (h : SubsetProgram 20 R) :
    ∃ (p : RAM.Program) (a c : ℕ), PreliminaryBound V R S p a c := by
  have u := Attempt.implement (Attempt.using_lists V.port R S V.schedule h 0)
  obtain ⟨p,a,c,w⟩ := standalone u (fun q => q.size_bound.1)
  refine ⟨p,(a+c)*9,9*c,fun q => ?_⟩
  have e := (w q).mono (conversion q (Attempt.profile V.port R S q) a c)
  constructor
  · intro ok
    rw [Attempt.output,dite_eq_left ok] at e
    exact ⟨(q.packet ok).output,(q.packet ok).correct,e⟩
  · intro fail
    rwa [Attempt.output,dite_eq_right fail] at e

/-- The stronger solver witnesses nonemptiness independently of the
substitution argument, which accepts every solver at the weaker price. -/
def PreliminaryTransfer : Prop :=
  Nonempty Solver ∧ ∃ (R : CoprimeSolver) (S : Backend.Tables 38), SubsetProgram 20 R ∧
    ∀ V : Solver, ∃ (p : RAM.Program) (a c : ℕ), PreliminaryBound V R S p a c

theorem preliminary_of_cfsg (classification : GI.CFSG) : PreliminaryTransfer := by
  obtain ⟨provider⟩ := descent_of_cfsg classification
  obtain ⟨L,hL⟩ := port_of_provider classification provider
  obtain ⟨R,h⟩ := subsets_service classification
  obtain ⟨⟨S⟩,_⟩ := backends classification
  exact ⟨⟨ofSharp L hL⟩,R,S,h,fun V => using_preliminary V R S h⟩

end GIE
