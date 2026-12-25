module

public import GIE.Seeds.Gates
public import GIE.Flow.Complete

@[expose] public section

/-! # Backward propagation through the successive pair colors of a prefix -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

theorem fiber_regular (x y z : Fin n) :
    Regular P.C.edge (P.fiber x y) (P.fiber x z) := by
  intro i u j v
  obtain ⟨f,a⟩ := P.coh.links ((P.in_fiber.mp u).trans (P.in_fiber.mp v).symm)
  apply card_equiv f
  intro b
  rw [mem_filter,mem_filter,P.in_fiber,P.in_fiber,(a b).1]
  exact and_congr_right fun _ => P.coh.edge (P.coh.swap (a b).2)

theorem fiber_spread (x : Fin n) (h : P.C.edge y z) :
    Spread P.G.Adj (P.fiber x y) (P.fiber x z) := by
  have e : flip P.C.edge = P.C.edge :=
    funext fun _ => funext fun _ => propext
      ⟨fun q => ⟨q.2.1,q.1,q.2.2.symm⟩,fun q => ⟨q.2.1,q.1,q.2.2.symm⟩⟩
  apply Spread.mono (spread (P.fiber_regular x y z) (by rw [e]; exact P.fiber_regular x z y)
    (P.in_fiber.mpr rfl) (P.in_fiber.mpr rfl) h)
  exact fun _ _ _ _ a => a.2.2

variable {P} {i j k : ℕ}

theorem Leg.fiber (a : P.Leg k i x z) (u : y ∈ P.fiber x z) : P.Leg k i x y :=
  a.transfer (P.in_fiber.mp u).symm

theorem Leg.band (a : P.Leg k i x z) (s : P.Minimum k) (l : 0 < i) (r : i < k) :
    ∃ W F, Band P.G.Adj P.t (P.fiber x z) W F ∧
      (∀ y ∈ F, P.G.Adj x y) ∧
      (∀ u ∈ W, u ∉ P.fiber x z → ∃ j, 0 < j ∧ j < i ∧ P.Leg k j x u) := by
  induction i using Nat.strong_induction_on generalizing z with
  | ind i ih =>
    have b := (a.many s l r).le
    by_cases c : i = 1
    · subst i
      exact ⟨_,_,.base b,fun y e => (a.fiber e).walk.edge.2.2,fun _ u v => (v u).elim⟩
    obtain ⟨y,p,e⟩ := a.walk.factor (show (i-1)+1 = i by omega)
    have f := a.front p e (by omega)
    obtain ⟨W,F,q,d,w⟩ := ih (i-1) (by omega) f (by omega) (by omega)
    have narrow (u) (v : u ∈ W) : ∃ j, 0 < j ∧ j < i ∧ P.Leg k j x u := by
      by_cases h : u ∈ P.fiber x y
      · exact ⟨_,by omega,by omega,f.fiber h⟩
      obtain ⟨j,t,a,g⟩ := w _ v h
      exact ⟨_,t,by omega,g⟩
    have clear : Disjoint (P.fiber x z) W := by
      apply disjoint_left.mpr
      intro u h v
      obtain ⟨j,_,t,g⟩ := narrow _ v
      exact t.not_ge ((a.fiber h).minimal s a.start rfl g.walk)
    have g := P.fiber_spread x (show P.C.edge z y from
      ⟨e.edge.2.1,e.edge.1,e.edge.2.2.symm⟩)
    exact ⟨_,_,q.prepend b clear g,d,fun u h m => narrow _ ((mem_union.mp h).resolve_left m)⟩

end Setup

end GIE.Seeds
