module

public import GITheory.Group.Height.Outer.Geck.Line.Basic

@[expose] public section

/-!
# Lifting a root frame

A lift records the same signed simple root and a paired monomial
representative. Both the elementary matrix and the coordinate read
from an arbitrary matrix specialize under these hypotheses.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}

namespace Frame

variable {C : Frame b K j} {D : Frame b k j}

structure Matches (s : Specialization K k) (C : Frame b K j) (D : Frame b k j) : Prop where
  simple : C.i = D.i
  sign : C.minus = D.minus
  paired : s.Paired C.g.val D.g.val

theorem exists_lift (s : Specialization K k) (D : Frame b k j) :
    ∃ C : Frame b K j, Matches s C D := by
  obtain ⟨g,hg,he⟩ := s.lift_monomial D.g
  exact ⟨⟨D.i,D.minus,g,by rw [he,D.hit]⟩,rfl,rfl,hg⟩

theorem Matches.element (h : Matches s C D) {a : K} {x : k} (ha : s.rel a x) :
    s.Paired (C.element a) (D.element x) := by
  have he : s.Paired (simpleElement C.i C.minus a) (simpleElement D.i D.minus x) := by
    rw [h.simple,h.sign]
    cases D.minus
    · exact Specialization.paired_positive D.i ha
    exact Specialization.paired_negative D.i ha
  exact (h.paired.mul he).mul h.paired.inv

theorem Matches.read (h : Matches s C D) {g : Rep b K} {u : Rep b k} (hg : s.Paired g u) :
    s.rel (C.read g) (D.read u) := by
  rw [Frame.read,Frame.read,h.simple,h.sign]
  exact ((h.paired.inv.mul hg).mul h.paired).delta _ _

theorem Matches.descend (h : Matches s C D) {g : Rep b K} {u : Rep b k}
    (hg : s.Paired g u) (hm : g ∈ C.root) : u ∈ D.root := by
  obtain ⟨a,rfl⟩ := C.mem_root _ |>.mp hm
  have he := h.read hg
  rw [read_element] at he
  exact ⟨_,(h.element he).unique hg⟩

end Frame
end GI.Geck.Bruhat
