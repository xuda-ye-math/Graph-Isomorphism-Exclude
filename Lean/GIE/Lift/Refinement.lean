module

public import GIE.Lift.Batch

@[expose] public section

/-! # Recovering a small group of candidate maps from a successful row comparison -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Occurrences GIE.Records GIE.Records.Weighted

variable {n m k t : ℕ}

theorem underlying {H : Type} [Group H] {a b : GeneratorCoset H} (h : a.solutions ⊆ b.solutions) :
    listGroup a.generators ≤ listGroup b.generators := by
  intro g hg
  have x : g * a.rep * b.rep⁻¹ ∈ listGroup b.generators := h (Fiber.in_old rfl ⟨g,hg⟩)
  have y : a.rep * b.rep⁻¹ ∈ listGroup b.generators := h (mem_rightSet_self ..)
  rw [mul_assoc] at x
  exact (listGroup b.generators).mul_mem_cancel_right y |>.mp x

structure Live where
  b : Batch
  z : GeneratorCoset (Maps b.n)
  good : z.solutions = b.task.solutions

namespace Live

variable (a : Live)

def group : Occurrences.Family a.b.F a.b.G (act a.b.k) :=
  ⟨a.z,fun p hp => ((a.b.exact p).mp (a.good ▸ hp)).2⟩

theorem small : GammaHat a.b.t a.group.K :=
  smaller (underlying (a := a.z) (b := a.b.old.z)
    (fun x hx => ((a.b.exact x).mp (a.good ▸ hx)).1)) a.b.old.small

def answer : Candidate a.b.n a.b.t :=
  (a.group.candidate ((by decide : 1 ≤ 5).trans a.b.bound) a.small).compress

theorem cover {w p : Maps a.b.n} (hw : w ∈ a.b.old.z.solutions)
    (h : ∀ i, a.b.F (p i) = act a.b.k w (a.b.G i)) :
    ∃ q ∈ a.answer.z.solutions,
      ∀ i, Closure.split a.b.t (fun x y => a.b.F x = a.b.F y) (q i) (p i) := by
  have r : w ∈ a.z.solutions := by rw [a.good]; exact (a.b.exact w).mpr ⟨hw,Same.via p h⟩
  rw [answer,Candidate.compress_eq]
  exact a.group.complete _ w r p h

end Live

namespace Batch

variable (b : Batch) (S : CoprimeSolver)

def live (z : GeneratorCoset (Maps b.n)) (e : (b.solve S).answer = some z) : Live :=
  ⟨b,z,by have h := (b.solve S).exact; rw [e] at h; exact h⟩

def next : Candidate.Pool b.n b.t :=
  match e : (b.solve S).answer with
  | none => none
  | some z => some (b.live S z e).answer

theorem none_case (e : (b.solve S).answer = none) : b.next S = none := by
  unfold next
  split <;> simp_all

theorem success {z} (e : (b.solve S).answer = some z) :
    b.next S = some (b.live S z e).answer := by
  unfold next
  split
  · simp_all
  · rename_i q hq
    obtain rfl := Option.some.inj (hq.symm.trans e)
    rfl

theorem short : Candidate.short (b.next S) := by
  cases e : (b.solve S).answer with
  | none => rw [none_case b S e]; simp [Candidate.short]
  | some z =>
    rw [success b S e]
    rintro c h
    obtain rfl := Option.some.inj h
    exact Candidate.compress_short _

theorem cover {w p : Maps b.n} (hw : w ∈ b.old.z.solutions)
    (h : ∀ i, b.F (p i) = act b.k w (b.G i)) :
    ∃ q ∈ Candidate.members (b.next S),
      ∀ i, Closure.split b.t (fun x y => b.F x = b.F y) (q i) (p i) := by
  have he : w ∈ answers (b.solve S).answer := by
    rw [(b.solve S).exact,b.exact]
    exact ⟨hw,Same.via p h⟩
  cases e : (b.solve S).answer with
  | none => rw [e] at he; exact he.elim
  | some z =>
    rw [success b S e]
    exact (b.live S z e).cover hw h

end Batch

end GIE.Lift
