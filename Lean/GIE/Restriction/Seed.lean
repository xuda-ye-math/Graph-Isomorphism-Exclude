module

public import GIE.Restriction.Ancestor

@[expose] public section

/-! # Every candidate obeys the prescribed seed coset

The zeroth block of a signature records the old class of a vertex.
All the information used here is common to the two palettes. -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv
open GIE.Transport GIE.Closure GIE.Records GIE.Records.Weighted

namespace Scene
variable {n : ℕ} {A B : Scene n} {p q : Maps n} {t d : ℕ}

theorem mark_back (h : ∀ i, A.mark (q i) = act 1 p (B.mark i)) (i j : Fin n) :
    A.seed (q i) ∧ q i = p j ↔ B.seed i ∧ i = j :=
  read_stamp (P := fun _ y => A.seed (q i) ∧ q i = y)
    (Q := fun _ y => B.seed i ∧ i = y) (w := p) (k := 1)
    (congrArg Prod.fst (h i)) 0 j

theorem signature_back (h : ∀ i,
    signature A.arc A.arc (A.partition t d) (q i) =
      act (width n) p (signature A.arc B.arc (B.partition t d) i)) (i j : Fin n) :
    A.partition t d (q i) (p j) ↔ B.partition t d i j := by
  have e := read_stamp (P := test A.arc A.arc (A.partition t d) (q i))
    (Q := test A.arc B.arc (B.partition t d) i) (w := p)
    (congrArg Prod.fst (h i)) (finProdFinEquiv (0,finProdFinEquiv (i,j))) j
  simpa [test_at] using e

end Scene

namespace Expansion
variable {u : Expansion} (S : CoprimeSolver) {q : Maps u.n}

def Obeys (u : Expansion) (q : Maps u.n) : Prop :=
  (∀ i, u.B.seed i ↔ u.A.seed (q i)) ∧
  ∃ z ∈ Candidate.members u.seed, ∀ i, u.B.seed i → z i = q i

theorem honors (d : ℕ) (hq : q ∈ Candidate.members (u.state S d)) : u.Obeys q := by
  induction d generalizing q with
  | zero =>
    rw [state] at hq
    obtain ⟨p,hp,h⟩ := u.first.ancestor S hq
    have e := Scene.mark_back (A := u.A) (B := u.B) (p := p) (q := q) h
    refine ⟨fun i => ⟨fun z => ((e i i).mpr ⟨z,rfl⟩).1, fun z => ?_⟩,
      p,hp,fun i z => ((e i i).mpr ⟨z,rfl⟩).2.symm⟩
    obtain ⟨j,hj⟩ := p.surjective (q i)
    exact ((e i j).mp ⟨z,hj.symm⟩).1
  | succ d ih =>
    rw [state] at hq
    obtain ⟨p,hp,h⟩ := (u.more d (u.state S d)).ancestor S hq
    obtain ⟨e,z,hz,hp'⟩ := ih hp
    have r (i : Fin u.n) : q i = p i ∨ ¬ u.A.seed (q i) ∧ ¬ u.A.seed (p i) :=
      (below u.A.color u.A.arc u.t u.A.seed d _ _
        ((Scene.signature_back (A := u.A) (B := u.B) (p := p) (q := q) (d := d) (t := u.t)
          h i i).mpr ((u.B.equiv u.t d).refl i))).2
    have agree (i) (a : u.B.seed i) : q i = p i :=
      (r i).resolve_right fun b => b.2 ((e i).mp a)
    refine ⟨fun i => ⟨fun a => (agree i a).symm ▸ (e i).mp a,fun a => ?_⟩,
      z,hz,fun i a => (hp' i a).trans (agree i a).symm⟩
    exact (e i).mpr (((r i).resolve_right fun b => b.1 a) ▸ a)

end Expansion
end GIE.Lift
