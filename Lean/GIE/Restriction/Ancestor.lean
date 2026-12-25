module

public import GIE.Lift.Sequence

@[expose] public section

/-! # Reading a lifted coset backwards

Each returned permutation has an ancestor in the preceding coset acting
on the old labels. This holds even if no isomorphism exists. -/

noncomputable section
namespace GIE.Occurrences.Family

open GI GI.FiniteAlgebra.Transport Equiv

variable {n : ℕ} {X H : Type} [Group H] {f g : Fin n → X} {π : H →* Perm X}

theorem ancestor (a : Family f g π) (t : ℕ) {q : Maps n}
    (hq : q ∈ (a.raw t).solutions) :
    ∃ p ∈ a.z.solutions, ∀ i, f (q i) = π p (g i) := by
  have m : q * a.rep⁻¹ ∈ listGroup (a.raw t).generators := hq
  obtain ⟨u,hu⟩ := a.contained t m
  let k := u.val.1
  have e : u.val.2 * a.rep = q := by
    change u.val.2 = q * a.rep⁻¹ at hu
    rw [hu,inv_mul_cancel_right]
  refine ⟨k.val * a.z.rep,Fiber.in_old rfl k,fun i => ?_⟩
  have r : f (u.val.2 (a.rep i)) = π k.val (f (a.rep i)) := (u.property (a.rep i)).1
  rw [← e,Perm.mul_apply,r,rep,a.based.value,map_mul,Perm.mul_apply]

end GIE.Occurrences.Family

namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

theorem Live.ancestor (a : Live) {q : Maps a.b.n} (hq : q ∈ a.answer.z.solutions) :
    ∃ p ∈ a.b.old.z.solutions, ∀ i, a.b.F (q i) = act a.b.k p (a.b.G i) := by
  rw [answer,Candidate.compress_eq] at hq
  obtain ⟨p,hp,x⟩ := a.group.ancestor a.b.t hq
  change p ∈ a.z.solutions at hp
  rw [a.good] at hp
  exact ⟨p,((a.b.exact p).mp hp).1,x⟩

theorem Batch.ancestor (b : Batch) (S : CoprimeSolver) {q : Maps b.n}
    (hq : q ∈ Candidate.members (b.next S)) :
    ∃ p ∈ b.old.z.solutions, ∀ i, b.F (q i) = act b.k p (b.G i) := by
  cases e : (b.solve S).answer with
  | none => rw [b.none_case S e] at hq; exact hq.elim
  | some z =>
    rw [b.success S e] at hq
    exact (b.live S z e).ancestor hq

theorem Stage.ancestor (s : Stage) (S : CoprimeSolver) {q : Maps s.n}
    (hq : q ∈ Candidate.members (s.output S)) :
    ∃ p ∈ Candidate.members s.old, ∀ i, s.F (q i) = act s.k p (s.G i) := by
  unfold output at hq
  cases e : s.old with
  | none => rw [e] at hq; exact hq.elim
  | some a =>
    rw [e] at hq
    exact (s.batch a).ancestor S hq

variable {n k : ℕ} {P Q : Fin k → Fin n → Prop} {w : Maps n}

theorem read_stamp (e : stamp P = push (Tuples.expand k w) (stamp Q))
    (r : Fin k) (x : Fin n) : P r (w x) ↔ Q r x := by
  rw [← at_cell P r (w x),e,pushed,← Tuples.expand_apply w r x]
  simpa using at_cell Q r x

end GIE.Lift
