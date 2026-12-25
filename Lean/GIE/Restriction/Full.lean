module

public import GIE.Restriction.Project

@[expose] public section

/-! # At a full closure the final histogram tests every ordered pair

The first palette contains the colour at the image pair. Positivity of
its count on the left forces the same colour in the singleton on the
right, even if a colour is missing from the second palette. -/

noncomputable section
namespace GIE.Lift

open GI GI.FiniteAlgebra.Transport Equiv GIE.Transport GIE.Closure

theorem Scene.colour_at {n : ℕ} {A B : Scene n} {p q : Maps n} {t d : ℕ}
    (h : ∀ i, Scene.signature A.arc A.arc (A.partition t d) (q i) =
      act (Scene.width n) p (Scene.signature A.arc B.arc (B.partition t d) i))
    (x y : Fin n) (single : point (B.partition t d) y) :
    B.arc x y = A.arc (q x) (q y) := by
  let r : Fin (n+1) := ⟨1,Nat.succ_lt_succ (Nat.zero_lt_of_lt x.isLt)⟩
  have e := read_stamp (P := Scene.test A.arc A.arc (A.partition t d) (q x))
    (Q := Scene.test A.arc B.arc (B.partition t d) x) (w := p)
    (congrArg Prod.fst (h x)) (finProdFinEquiv (r,finProdFinEquiv (q x,q y))) y
  simp only [Scene.test_at,show r.val = 1 from rfl] at e
  have a := (Scene.signature_back h y y).mpr ((B.equiv t d).refl y)
  have b : 0 < mass (A.partition t d) A.arc (q x) (p y) (A.arc (q x) (q y)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨q y,(A.equiv t d).symm a,rfl⟩⟩,inferInstance⟩
  have c : 0 < mass (B.partition t d) B.arc x y (A.arc (q x) (q y)) := by
    have v := e.mp (.inr ⟨by decide,not_lt.mpr b⟩)
    exact le_of_not_gt (v.resolve_left fun z => Nat.one_ne_zero z.1).2
  obtain ⟨⟨z,f,g⟩⟩ := (Nat.card_pos_iff.mp c).1
  exact (single z f).symm ▸ g

namespace Expansion

variable {u : Expansion} (S : CoprimeSolver) {q : Maps u.n}

theorem full_arc (hq : q ∈ Candidate.members (u.output S))
    (all : ∀ y, u.right y) (x y : Fin u.n) : u.B.arc x y = u.A.arc (q x) (q y) := by
  unfold output at hq
  cases e : u.n*u.n with
  | zero =>
    have h := Nat.mul_pos (Nat.zero_lt_of_lt x.isLt) (Nat.zero_lt_of_lt x.isLt)
    omega
  | succ d =>
    rw [e,state] at hq
    obtain ⟨p,_,w⟩ := (u.more d (u.state S d)).ancestor S hq
    apply Scene.colour_at (A := u.A) (B := u.B) (p := p) (q := q) (d := d) (t := u.t) w
    rw [u.B.stationary u.t e]
    exact all y

/-- A lift may change the representative, but only within an old
class. In particular it never changes the original vertex colour. -/
theorem keeps_color (d : ℕ) (hq : q ∈ Candidate.members (u.state S d)) (x : Fin u.n) :
    u.B.color x = u.A.color (q x) := by
  induction d generalizing q with
  | zero =>
    rw [state] at hq
    obtain ⟨p,_,h⟩ := u.first.ancestor S hq
    exact congrArg Prod.snd (h x).symm
  | succ d ih =>
    rw [state] at hq
    obtain ⟨p,hp,h⟩ := (u.more d (u.state S d)).ancestor S hq
    have a := (Scene.signature_back (A := u.A) (B := u.B) (p := p) (q := q)
      (d := d) (t := u.t) h x x).mpr ((u.B.equiv u.t d).refl x)
    exact (ih hp).trans (below u.A.color u.A.arc u.t u.A.seed d _ _ a).1.symm

open GIE.Boundary

/-- On a full closure the same coset represents the exact set of maps.
If only one side is full, there is no map and the coset must be empty. -/
def ExactOnFull (u : Expansion) (r : Candidate.Result u.size) : Prop :=
  ((∀ x, u.left x) ∨ (∀ x, u.right x)) → ∀ v,
    v ∈ answers r ↔ ∃ f, u.Genuine f ∧ Shows u.left u.right f v

theorem exact_on_full (u : Expansion) : u.ExactOnFull (u.projected S) := by
  intro all v
  constructor
  · intro hv
    obtain ⟨f,hf,h⟩ := (u.projected_iff S v).mp hv
    obtain ⟨m,e⟩ := restricts S hf
    have right : ∀ x, u.right x := all.elim (fun a x => (m x).mpr (a (f x))) id
    exact ⟨f,⟨⟨keeps_color S _ hf,e.1,full_arc S hf right⟩,e.2⟩,h⟩
  · rintro ⟨f,hf,h⟩
    obtain ⟨w,hw,e⟩ := (u.meets S).2.2.2 f hf
    exact e.unique h ▸ hw

end Expansion
end GIE.Lift
