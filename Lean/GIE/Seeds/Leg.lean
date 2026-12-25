module

public import GIE.Seeds.Walk
public import GIE.Seeds.Cells

@[expose] public section

/-! # Initial segments of a shortest walk between distinct blocks -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P} {i j k m : ℕ}

theorem cross.swap (a : P.cross x y) : P.cross y x := ⟨a.2.1,a.1,a.2.2.symm⟩

theorem cross.diff (a : P.cross x y) : x ≠ y := fun v => a.2.2 (congrArg _ v)

theorem cross.out (a : P.cross x y) : y ∉ P.part x :=
  fun v => a.2.2 (P.identify (P.belong a.1).2 v).2.symm

theorem cross.transfer (a : P.cross x y) (e : P.c x y = P.c u v) : P.cross u v := by
  have l := P.transfer a.1 (P.coh.start e)
  have r := P.transfer a.2.1 (P.coh.start (P.coh.swap e))
  refine ⟨l,r,fun k => a.out ?_⟩
  have m : v ∈ P.part u := k.symm ▸ P.self (P.belong r).1
  exact P.mem.mpr ⟨(P.belong a.2.1).1,(P.coh.close e).mpr (P.mem.mp m).2⟩

theorem cross.many (a : P.cross x y) : P.t < (P.fiber x y).card :=
  P.fiber_large (P.belong a.2.1).1 a.out

theorem Minimum.same (m : P.Minimum k) (l : P.member x) (r : P.member y)
    (a : P.Go i x y) (u : i < k) : P.part x = P.part y :=
  Classical.byContradiction fun z => u.not_ge (m ⟨l,r,z⟩ a)

structure Leg (P : Setup n) (k i : ℕ) (x z : Fin n) : Prop where
  start : P.member x
  walk : P.Go i x z
  finish : ∃ y j, P.cross x y ∧ P.Go j z y ∧ i+j = k

namespace Leg

theorem live (a : P.Leg k i x z) : P.C.rest z := a.walk.live (P.belong a.start).1

theorem transfer (a : P.Leg k i x z) (e : P.c x z = P.c u v) :
    P.Leg k i u v := by
  obtain ⟨y,j,b,p,l⟩ := a.finish
  obtain ⟨f,r⟩ := P.coh.links e
  have t := b.transfer (r y).1
  exact ⟨t.1,a.walk.transfer e,f y,j,t,p.transfer (P.coh.swap (r y).2),l⟩

theorem front (a : P.Leg k i x z) (n : P.Go j x u) (w : P.Go m u z) (c : j+m = i) :
    P.Leg k j x u := by
  obtain ⟨y,l,e,p,b⟩ := a.finish
  exact ⟨a.start,n,y,_,e,w.append p,by omega⟩

theorem minimal (a : P.Leg k i x z) (s : P.Minimum k) (b : P.member u)
    (h : P.part x = P.part u) (p : P.Go j u z) : i ≤ j := by
  obtain ⟨y,l,e,v,c⟩ := a.finish
  have w : P.cross u y := ⟨b,e.2.1,fun t => e.2.2 (h.trans t)⟩
  have r := s w (p.append v)
  omega

theorem unique (a : P.Leg k i x z) (s : P.Minimum k) (b : P.Leg k j u z)
    (l : i+j < k) : P.part x = P.part u ∧ i = j := by
  have w := s.same a.start b.start (a.walk.append b.walk.swap) l
  exact ⟨w,le_antisymm (a.minimal s b.start w b.walk) (b.minimal s a.start w.symm a.walk)⟩

theorem outside (a : P.Leg k i x z) (s : P.Minimum k) (u : 0 < i) (v : i < k) :
    ¬P.member z := by
  intro b
  exact u.not_ge (a.minimal s b (s.same a.start b a.walk v) .zero)

theorem many (a : P.Leg k i x z) (s : P.Minimum k) (u : 0 < i) (v : i < k) :
    P.t < (P.fiber x z).card :=
  P.fiber_large a.live (fun h => a.outside s u v ⟨_,(P.belong a.start).2,h⟩)

end Leg

end Setup

end GIE.Seeds
