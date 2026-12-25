module

public import GIE.Anchors.Words
public import GIE.Backend.Identity
public import GIE.Model.Bound
public import GIE.Machine.First

@[expose] public section

/-! # The union of all full-closure trials

Choose a source tuple before trying its possible images. No spanning
promise is required of the second graph. -/

noncomputable section
namespace GIE.Anchors

open GI Equiv GI.FiniteAlgebra.Transport GIE.Closure GIE.Lift
open GIE.Arrays GIE.Transport GIE.Boundary
open scoped Classical

variable {n k t : ℕ}

def unitSeed (n t : ℕ) : Candidate n t where
  z := ⟨[],1⟩
  small := by
    change GammaHat t (listGroup ([] : List (Maps n)))
    rw [show listGroup ([] : List (Maps n)) = ⊥ by simp [listGroup]]
    exact GammaHat.of_injective (1 : (⊥ : Subgroup (Maps n)) →* Maps t)
      (fun _ _ _ => Subsingleton.elim ..) (GammaHat.perm (by simp))

def paint (G : SimpleGraph (Fin n)) (a : Code n k) : Scene n :=
  ⟨ink a,fun _ => False,fun x y => binary (G.Adj x y)⟩

theorem paints (G : SimpleGraph (Fin n)) (a : Code n k) (t : ℕ) :
    (paint G a).domain t = ordinary G t (support a) := by
  rw [← Scene.plain_domain]
  have e : start (ink a) (fun _ => False) = start (fun _ => ([] : Bits)) (support a) := by
    funext x y
    simp [start,ink_eq]
  unfold Scene.domain cl final
  simp only [paint,Scene.plain,e]

def Iso (G H : SimpleGraph (Fin n)) : Set (Maps n) :=
  {p | ∀ x y, G.Adj x y ↔ H.Adj (p x) (p y)}

theorem closed (G H : SimpleGraph (Fin n)) : TernaryClosed (Iso G H) := by
  intro p q r a b c x y
  refine (c x y).trans (Iff.trans ?_ (a (q⁻¹ (r x)) (q⁻¹ (r y))))
  simpa using (b (q⁻¹ (r x)) (q⁻¹ (r y))).symm

structure Pair where
  n : ℕ
  G : SimpleGraph (Fin n)
  H : SimpleGraph (Fin n)
  t : ℕ
  bound : 5 ≤ t
  k : ℕ

namespace Pair
variable (u : Pair) (S : CoprimeSolver)

abbrev width := span u.n u.k
abbrev count := u.width
abbrev Index := Fin u.count

def spans (a : u.Index) := ∀ x, (paint u.G a).domain u.t x

theorem available : (∃ a, u.spans a) ↔ Spans u.G u.t u.k := by
  simp only [spans,Spans,paints]

theorem possible : ∃ a, (∃ j, u.spans j) → u.spans a := by
  by_cases e : ∃ a, u.spans a
  · exact ⟨e.choose,fun _ => e.choose_spec⟩
  · exact ⟨⟨0,pow_pos (Nat.succ_pos _) _⟩,fun h => (e h).elim⟩

def source := Machine.first u.possible

theorem spanning (h : Spans u.G u.t u.k) : u.spans u.source :=
  Machine.first_hit u.possible (u.available.mpr h)

def task (i : u.Index) : Expansion :=
  ⟨u.n,u.t,u.bound,paint u.H i,paint u.G u.source,some (unitSeed u.n u.t)⟩

def usable (i : u.Index) := ∀ x, (u.task i).right x

def trial (i : u.Index) : Candidate.Result u.n :=
  if u.usable i then ((u.task i).output S).map Candidate.z else none

def answer := unite (u.trial S)

theorem trial_iff (i : u.Index) (p : Maps u.n) :
    p ∈ answers (u.trial S i) ↔ u.usable i ∧ p ∈ Candidate.members ((u.task i).output S) := by
  by_cases h : u.usable i
  · rw [trial,ite_eq_left h,and_iff_right h]
    rfl
  · rw [trial,ite_eq_right h]
    exact ⟨fun e => e.elim,fun e => (h e.1).elim⟩

theorem sound (i : u.Index) {p : Maps u.n} (h : p ∈ answers (u.trial S i)) :
    p ∈ Iso u.G u.H := by
  obtain ⟨a,b⟩ := (u.trial_iff S i p).mp h
  exact fun x y => Iff.of_eq (binary_injective
    (Expansion.full_arc (u := u.task i) S b a x y))

theorem complete (h : Spans u.G u.t u.k) {p : Maps u.n} (hp : p ∈ Iso u.G u.H) :
    ∃ i, p ∈ answers (u.trial S i) := by
  let i := move p u.source
  have f : u.usable i := u.spanning h
  have m : (u.task i).A.Matches (u.task i).B p :=
    ⟨ink_move p u.source,fun _ => Iff.rfl,fun x y => congrArg binary (propext (hp x y))⟩
  have b : (u.task i).Allowed p :=
    ⟨_,mem_rightSet_self _ (unitSeed u.n u.t).z.rep,fun _ e => False.elim e⟩
  obtain ⟨q,hq,e⟩ := Expansion.complete S m b
  have r : q = p := Equiv.ext fun x => e x (f x)
  exact ⟨i,(u.trial_iff S i p).mpr ⟨f,r ▸ hq⟩⟩

theorem exact (h : Spans u.G u.t u.k) : answers (u.answer S) = Iso u.G u.H :=
  unite_exact _ (fun _ => ⟨u.complete S h,fun ⟨i,e⟩ => u.sound S i e⟩) (closed _ _)

def fiber (h : Spans u.G u.t u.k) : Fiber (Iso u.G u.H) (u.n * u.n) :=
  ⟨u.answer S,u.exact S h,compact_short _⟩

end Pair
end GIE.Anchors
