module

public import GIReduce.Abelian.Types.Issue
public import GIReduce.Abelian.Types.Request
public import GITheory.Abelian.Types.Generate

@[expose] public section

/-!
# The principal reduction to one normalized preliminary request

The original and the old kernel generators give all synchronized lifts.
Normalize the request on the actual numbered chart, using only top
readout and lifts on its first source. The correctness contract concerns
only a normalized question on the realized branch.
-/

namespace GI.Abelian.Types.Projection.Recovery

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    {p : Projection H Q} (L : p.Recovery) (ρ : LinearRight F G V)

open GI.Abelian.Preliminary GI.FiniteAlgebra.Transport

variable [Finite V] [Fintype (Index ρ H)] [DecidableEq (Index ρ H)]
    (M : Index ρ H → Index ρ H → Option (GeneratorCoset G))
    (x y : V) (rows : List (Index ρ H)) (hr : ∀ a, a ∈ rows)
    (t : Option (GeneratorCoset Q)) (C : p.Chart ρ)
    (s : List G) (hs : listGroup s = ⊤) (k : List H) (hk : listGroup k = ⊤)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m)) (hu : Function.Injective u)
    (r : List (p.synchronized ρ))
    {X : Type*} [Fintype X] [DecidableEq X]
    (U : GI.Service.Domain G X) (A : ∀ a : Request C.map.range, a.Reply)

omit [DecidableEq (Index ρ H)] in
theorem chart_outer : C.map.ker ≤ (p.outer ρ).ker :=
  fun z hz => ((p.denote_kernel ρ z).mp (C.kernel hz)).1

def issue := ChartAnswer.issue (p.outer ρ) C.map (chart_outer ρ C)
  (p.generators ρ rows s k) (p.generated ρ rows s k hr hs hk) u hu
  (p.together ρ) s r U (L.values ρ M rows t C)

theorem issue_count :
    ((L.issue ρ M rows hr t C s hs k hk u hu r U).requests A).length ≤ 1 :=
  ChartAnswer.issue_count _ _ _ _ _ _ _ _ _ _ _ _ _

variable (h : Exact ρ M x y) (ht : answers t = p.top ρ '' p.seek ρ x y)

include h ht in
theorem issue_normalized (b : Request C.map.range)
    (hb : b ∈ (L.issue ρ M rows hr t C s hs k hk u hu r U).requests A) :
    b.Normalized (chartDenote (p.denote ρ) C.map C.kernel) (p.top ρ) (p.kernelProduct ρ) := by
  rw [issue,ChartAnswer.issue_requests] at hb
  obtain ⟨z,hz,hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨ha,hb',hf⟩ := L.request_input ρ M x y rows t C h hr ht s hs z
    (Option.mem_toList.mp hz)
  exact ChartAnswer.normalized (p.outer ρ) C.map _ _ _ u hu A (p.denote ρ) C.kernel
    (p.top ρ) (MonoidHom.ext fun w => (p.denote_top ρ w).symm) (p.kernelProduct ρ)
    _ ha hb' hf b hb

include h ht in
theorem issue_exact (hd : listGroup r = (p.denote ρ).ker)
    (hA : ∀ b ∈ (L.issue ρ M rows hr t C s hs k hk u hu r U).requests A,
      b.Normalized (chartDenote (p.denote ρ) C.map C.kernel) (p.top ρ) (p.kernelProduct ρ) →
      b.Good (chartDenote (p.denote ρ) C.map C.kernel) (A b)) :
    answers ((L.issue ρ M rows hr t C s hs k hk u hu r U).run A) = {g | ρ.act g x = y} := by
  rw [issue,ChartAnswer.issue_run]
  refine L.request_eq ρ M x y rows t C h hr ht s hs r hd U _ ?_
  intro z hz
  obtain ⟨ha,hb,hf⟩ := L.request_input ρ M x y rows t C h hr ht s hs z hz
  refine ChartAnswer.run_eq (p.outer ρ) C.map _ _ _ u hu A (p.denote ρ) C.kernel
    (p.top ρ) (MonoidHom.ext fun w => (p.denote_top ρ w).symm) (p.kernelProduct ρ)
    _ ha hb hf ?_
  intro b hb'
  apply hA
  rw [issue,ChartAnswer.issue_requests]
  exact List.mem_flatMap.mpr ⟨z,Option.mem_toList.mpr hz,hb'⟩

end GI.Abelian.Types.Projection.Recovery
