module

public import GIE.Search.Reply
public import GIE.Model.Bound

@[expose] public section

/-! # Positive and negative decisions both include two stabilizer chains -/

noncomputable section
namespace GIE.Groups

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv GIE.Trees GIE.Arrays GIE.Machine

variable {n b t : ℕ}
open GIE.Search GI.Recovery

def free (u : Room) : Ask := ⟨u,fun _ _ => False⟩

theorem cross (u : Room) : GI.Correct u.G u.H (free u).output := by
  have h := answer_spec u (free u).pins
  change (match (free u).output with
    | none => ¬ (free u).yes
    | some p => accepts u (free u).pins p) at h
  cases e : (free u).output with
  | none =>
    rw [e] at h
    rintro ⟨p⟩
    exact h ⟨p.toEquiv,fun _ _ => p.map_rel_iff.symm,fun _ _ h => h.elim⟩
  | some p => rw [e] at h; exact h.1

structure Side where
  n : ℕ
  G : Graph n
  plan : Settings
  ready : (bare G).Pass plan.b plan.t plan.k

def fixes (x y : Fin n) : Pins n := pin (fun i j => i.val < x.val ∧ j = i) x.val y

namespace Side

variable (s : Side)

def diagonal (x : Fin s.n) : Room := ⟨s.n,x.pos,s.G,s.G,s.plan,s.ready,s.ready⟩

def prescribe (x y : Fin s.n) : Ask := ⟨s.diagonal x,fixes x y⟩

def trials : Trials s.n := fun x y => (s.prescribe x y).output

def generators := collect s.trials

theorem valid (x y : Fin s.n) (p : Maps s.n) :
    accepts (s.diagonal x) (fixes x y) p ↔ Trial s.G x y p := by
  constructor
  · rintro ⟨a,f⟩
    exact ⟨a,fun i h => f i i (.inl ⟨h,rfl⟩),f x y (.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨h,u,v⟩
    refine ⟨h,?_⟩
    rintro i j (⟨a,rfl⟩|⟨a,rfl⟩)
    · exact u _ a
    · exact (congrArg p (Fin.ext a)).trans v

theorem exact : ExactTrials s.G s.trials := by
  intro x y
  have h := answer_spec (s.diagonal x) (fixes x y)
  unfold trials prescribe Ask.output
  cases e : answer (s.diagonal x) (fixes x y) with
  | none =>
    rw [e] at h
    rintro ⟨p,a⟩
    exact h ⟨p,(s.valid x y p).mpr a⟩
  | some p => rw [e] at h; exact (s.valid x y p).mp h

theorem full : GeneratesAut s.G s.generators := s.exact.generates

end Side

end GIE.Groups
