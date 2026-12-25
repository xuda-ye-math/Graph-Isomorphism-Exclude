module

public import Isomorphism.LogSquared.ReplayRAM.Local

@[expose] public section

/-! # One bit program for the whole recursive response function -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

namespace Source

variable (A : Source) {k : ℕ}

structure Root where
  d : ℕ
  hd : 5 ≤ d
  j : Faithful.Input d

def Root.size (r : Root) := r.j.degree

theorem total (a b : ℕ) :
    Paid Root.size Root.d (fun r => A.bill a b r.d r.j r.hd) := by
  have tree : Paid Root.size Root.d (fun r => ((A.driver r.d r.hd).solve r.j).tree.cost) :=
    ⟨A.a + A.base.fee,A.b + A.m + 1 + 1 + 4*(2*A.m),
      fun r => (A.prices r.d r.hd).cost A.base (by have := r.hd; omega) r.j⟩
  let c := Paid.const Root.size Root.d
  have n := Paid.input Root.size Root.d
  have overhead := ((Paid.scale Root.size Root.d).pow a).add (c 11)
  exact overhead.mul ((((n.add (c 2)).add (c 0)).add tree).pow _)

theorem port (E : Engine A.actual k)
    (h : Paid Visit.size Visit.d (fun v => E.fee (A.deck v))) :
    Nonempty (Wide.Wire.FaithfulPort A.answers k) := by
  obtain ⟨a,b,localTime⟩ := A.elapsed E h
  obtain ⟨r,t,totalTime⟩ := A.total a b
  refine ⟨A.code E,r,t,?_⟩
  intro d hd j s hs clean
  exact (A.charge E a b localTime d hd j s hs clean).mono (totalTime ⟨d,hd,j⟩)
end Source

end GI.LogSquared.Replay
end
