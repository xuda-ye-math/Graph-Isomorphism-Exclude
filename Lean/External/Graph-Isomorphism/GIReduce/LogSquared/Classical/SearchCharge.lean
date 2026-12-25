module

public import GIReduce.LogSquared.Classical.FixedCharge
public import GIReduce.LogSquared.Classical.DistinctCharge
public import GIReduce.LogSquared.Classical.Exploration
public import GITheory.LogSquared.Classical.MatrixList

@[expose] public section

/-!
# Four query estimates for the same fixed-space output

Equation generation, table preparation, individual evaluations, local
list operations and binary costs are separate obligations.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module Natural GI.FiniteAlgebra

variable {G I J E V : Type} [Group G] [Group J] [Field E] [DecidableEq E]
    [AddCommGroup V] [Module E V] [MulAction G I] [DecidableEq I]
    (ρ : G →* (V ≃ₗ[E] V)) (Q : ProjectiveRight E J V)
    (t : List G) (u : List I) {v : List V} (hv : Spans E v)
    (fs : List (Dual E V)) (gens : List J) (m b : ℕ)

def SearchCounts : Prop :=
  let _ := formEq hv
  let roots := seeds ρ t u v fs
  let forms := v.map (Dual.eval E V)
  let lines := joined (dualAction Q) forms gens b roots
  Counted Elimination.service (Elimination.allFixed ρ t u v fs)
    (samples ρ t u v fs) (u.length*((t.length*v.length)*(2*fs.length))) ∧
  Counted Elimination.service (Elimination.choose v (samples ρ t u v fs))
    roots ((u.length*fs.length)*(2*v.length)) ∧
  roots.length ≤ m ∧
  (∀ x ∈ roots, Minors.Checked Q x (Minors.rounds v gens b)
    (search (dualAction Q) forms x gens b) (b*Minors.roundPrice b gens.length v.length)) ∧
  lines.length ≤ m*b ∧
  Counted Distinct.scalar (Distinct.prune v lines)
    (fixedList ρ (dualAction Q) t u hv fs gens b) ((m*b)^2*v.length^2)

variable {t u fs gens b} [FiniteDimensional E V] [Finite J] [Fintype I]

theorem search_counts (μ : G →* J) (hl : Lifts (dualAction Q) μ (contra ρ))
    (h : fixedSpan ρ I = ⊤) (ht : ∀ g, g ∈ t) (hu : ∀ i, i ∈ u)
    (hf : Spans E fs) (hb : μ.range.index * Fintype.card I ≤ b) :
    SearchCounts ρ Q t u hv fs gens (finrank E V) b := by
  let _ := formEq hv
  obtain ⟨hlen,_,hc⟩ := seeds_spec ρ ht hu hv hf h
  have he := hv.image (Dual.eval E V) (bijective_dual_eval E V).2
  have ha (x) (hx : x ∈ seeds ρ t u v fs) :=
    (outer_cover (dualAction Q) μ _ hl (hc x hx).2).mono hb
  have hw := (joined_length (dualAction Q) (s := gens) he
    (xs := seeds ρ t u v fs) (fun x hx => ⟨(hc x hx).1,ha x hx⟩)).trans
      (Nat.mul_le_mul_right b hlen)
  exact ⟨Elimination.allFixed_spec _ _ _ _ _,Elimination.final_spec _ _ _ _ _,hlen,
    fun x hx => Minors.rounds_spec Q x hv (hc x hx).1 (ha x hx) gens b,hw,
    (Distinct.prune_spec hv _).relax (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 2))⟩

end GI.LogSquared.Classical.Twist.Data
