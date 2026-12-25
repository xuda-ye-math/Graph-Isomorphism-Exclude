module

public import GITheory.Position.Equalizer.Halves
public import GIReduce.Position.Batches.Domain
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Solve the one-position equality by a pair orbit

The point stabilizer is the kernel of the complete local observation.
The two anchor images determine whether an entire branch passes. Only
the orbit of a pair of points is enumerated, even for a large local group.
-/

namespace GI.Position.Equalizer

open Batches WreathAction GI.FiniteAlgebra.Transport

variable {S P : Type*} [Group S] (ρ : RightAction S P) (u : P)

def paired := (ρ.comap (MonoidHom.fst S S)).prod (ρ.comap (MonoidHom.snd S S))

abbrev sameImage (g : S × S) := ρ.act u g.1 = ρ.act u g.2

variable [Fintype P] [DecidableEq P] (p : GeneratorCoset (S × S))

def successes :=
  (spread (paired ρ) (u,u) p).filter fun q =>
    decide (ρ.act u q.rep.1 = ρ.act u q.rep.2)

def single := GeneratorCoset.mergeSuccesses (successes ρ u p)

theorem success_count : (successes ρ u p).length ≤ Fintype.card P^2 := by
  refine (List.length_filter_le _ _).trans ((spread_length _ _ _).trans_eq ?_)
  rw [Fintype.card_prod,pow_two]

theorem branch_iff {q : GeneratorCoset (S × S)} (hq : q ∈ spread (paired ρ) (u,u) p)
    {g : S × S} (hg : g ∈ q.solutions) : sameImage ρ u g ↔ sameImage ρ u q.rep := by
  have he : (ρ.act u g.1,ρ.act u g.2) = (ρ.act u q.rep.1,ρ.act u q.rep.2) :=
    constant _ _ _ hq hg
  unfold sameImage
  exact (congrArg (fun v : P × P => v.1 = v.2) he).to_iff

theorem success_iff (g : S × S) :
    (∃ q ∈ successes ρ u p, g ∈ q.solutions) ↔ g ∈ p.solutions ∧ sameImage ρ u g := by
  constructor
  · rintro ⟨q,hq,hg⟩
    obtain ⟨hs,hm⟩ := List.mem_filter.mp hq
    exact ⟨spread_subset _ _ _ hs hg,(branch_iff ρ u p hs hg).mpr (of_decide_eq_true hm)⟩
  · rintro ⟨hg,hm⟩
    obtain ⟨q,hq,h⟩ := spread_covers (paired ρ) (u,u) p hg
    exact ⟨q,List.mem_filter.mpr ⟨hq,decide_eq_true ((branch_iff ρ u p hq h).mp hm)⟩,h⟩

universe v
variable {G X : Type v} [Group G] {w : S →* Wreath G X} (R : Domain w P) (x : X)

omit [Fintype P] [DecidableEq P] in
theorem single_agrees (g : S × S) : agrees w {x} g ↔ sameImage R.action (R.anchor x) g := by
  rw [agrees,Slots.mem_lock]
  simp only [Finset.mem_singleton,forall_eq,R.exact,RightAction.mem_stabilizer,RightAction.act_mul]
  rw [RightAction.act_eq_iff,inv_inv]
  exact eq_comm

theorem single_correct (hp : ready w {x} p) :
    answers (single R.action (R.anchor x) p) = constrained w {x} p := by
  have h : (⋃ q ∈ successes R.action (R.anchor x) p, q.solutions) = constrained w {x} p := by
    ext g
    rw [Set.mem_iUnion₂]
    simp only [exists_prop,success_iff]
    exact and_congr_right' (single_agrees R x g).symm
  exact (GeneratorCoset.mergeSuccesses_correct _ (h.symm ▸ closed w hp)).trans h

end GI.Position.Equalizer
