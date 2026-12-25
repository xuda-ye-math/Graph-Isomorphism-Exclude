module

public import GIE.Pasting.Link

@[expose] public section

/-! # A successful trial retains all genuine maps and only extendible core maps -/

noncomputable section
namespace GIE.Pasting

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}
open GIE.Actions GIE.Arrays

open GIE.Lift GIE.Occurrences

structure Trial where
  q : Stage
  c : Constraints q.n q.t

namespace Trial

variable (u : Trial) (R : CoprimeSolver) {l : ℕ} (S : Backend.Tables l)

def found (z : Candidate u.q.n u.q.t) : Candidate.Result u.q.n := ((u.q.batch z).solve R).answer

def runAt (z : Candidate u.q.n u.q.t) : Candidate.Result u.q.n :=
  match e : u.found R z with
  | none => none
  | some v => ((Link.mk ((u.q.batch z).live R v e) u.c).solve S).answer

def run := u.q.old.bind (u.runAt R S)

def fixed (z : Candidate u.q.n u.q.t) (v : GeneratorCoset (Maps u.q.n))
    (e : u.found R z = some v) : Link := ⟨(u.q.batch z).live R v e,u.c⟩

theorem missing {z} (h : u.found R z = none) : u.runAt R S z = none := by
  unfold runAt
  split <;> simp_all

theorem present {z v} (h : u.found R z = some v) :
    u.runAt R S z = ((u.fixed R z v h).solve S).answer := by
  unfold runAt
  split
  · simp_all
  · rename_i y hy
    obtain rfl := Option.some.inj (hy.symm.trans h)
    rfl

theorem kept {z v} (h : u.found R z = some v) (w : Maps u.q.n) :
    w ∈ v.solutions ↔ w ∈ z.z.solutions ∧ Same u.q.F u.q.G (Lift.act u.q.k w) := by
  have eq := ((u.q.batch z).live R v h).good
  exact (iff_of_eq (congrArg (fun y : Set (Maps u.q.n) => w ∈ y) eq)).trans
    ((u.q.batch z).exact w)

theorem sound {w : Maps u.q.n} (h : w ∈ answers (u.run R S)) : Can u.q u.c w := by
  unfold run at h
  cases p : u.q.old with
  | none => rw [p] at h; exact h.elim
  | some z =>
    rw [p,Option.bind_some] at h
    cases e : u.found R z with
    | none => rw [u.missing R S e] at h; exact h.elim
    | some v =>
      rw [u.present R S e] at h
      let x := u.fixed R z v e
      have r : w ∈ (fun a : x.a.group.K => a.val*x.a.z.rep) '' x.box.solutions := by
        exact (show answers (x.solve S).answer = _ from (x.solve S).exact) ▸ h
      obtain ⟨a,ha,rfl⟩ := r
      refine ⟨?_,x.lift a,fun i => ⟨x.moved a i,(x.solution a).mp ha i⟩⟩
      rw [p]
      exact ((u.kept R e _).mp (Fiber.in_old rfl a)).1

theorem complete {w : Maps u.q.n} (h : Must u.q u.c w) : w ∈ answers (u.run R S) := by
  obtain ⟨h,d,k⟩ := h
  unfold run
  cases p : u.q.old with
  | none => rw [p] at h; exact h.elim
  | some z =>
    rw [p] at h
    rw [Option.bind_some]
    have r : w ∈ answers (u.found R z) := by
      have v := ((u.q.batch z).exact w).mpr ⟨h,d⟩
      exact ((u.q.batch z).solve R).exact.symm ▸ v
    cases e : u.found R z with
    | none => rw [e] at r; exact r.elim
    | some v =>
      rw [e] at r
      rw [u.present R S e]
      let x := u.fixed R z v e
      let a : x.a.group.K := ⟨w*v.rep⁻¹,r⟩
      have t : a.val * x.a.z.rep = w := inv_mul_cancel_right w v.rep
      have hit : a ∈ x.box.solutions := by
        apply (x.solution a).mpr
        intro j
        have g := x.moved a j
        rw [t] at g ⊢
        exact k _ _ g
      have v' : w ∈ (fun g : x.a.group.K => g.val * x.a.z.rep) '' x.box.solutions := ⟨a,hit,t⟩
      exact (x.solve S).exact.symm ▸ v'

theorem short {z} (h : u.run R S = some z) : z.generators.length ≤ (u.q.n+1)^2 := by
  unfold run at h
  obtain ⟨a,_,g⟩ := Option.bind_eq_some_iff.mp h
  cases e : u.found R a with
  | none => rw [u.missing R S e] at g; cases g
  | some v =>
    rw [u.present R S e] at g
    exact ((u.fixed R a v e).solve S).short z g

end Trial

end GIE.Pasting
