module

public import GIE.Seeds.Cells

@[expose] public section

/-! # The rim of a component after a block is removed -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

def off (D : Finset (Fin n)) (x y : Fin n) := P.C.edge x y ∧ x ∉ D ∧ y ∉ D

instance (D : Finset (Fin n)) : Std.Symm (P.off D) :=
  ⟨fun _ _ m => ⟨⟨m.1.2.1,m.1.1,m.1.2.2.symm⟩,m.2.2,m.2.1⟩⟩

abbrev avoids (D : Finset (Fin n)) := Relation.ReflTransGen (P.off D)

structure Component (D S : Finset (Fin n)) : Prop where
  inhabited : S.Nonempty
  sub : ∀ x ∈ S, P.C.rest x
  away : Disjoint D S
  next : ∀ x ∈ S, ∀ y, P.C.edge x y → y ∈ D ∨ y ∈ S
  path : ∀ x ∈ S, ∀ y ∈ S, P.avoids D x y

theorem component (D : Finset (Fin n)) (v : P.C.rest x) (e : x ∉ D) :
    ∃ S, P.Component D S ∧ x ∈ S := by
  let S := univ.filter (P.avoids D x)
  have j {i} : i ∈ S ↔ P.avoids D x i := by simp [S]
  have h {i} (u : i ∈ S) : P.C.rest i ∧ i ∉ D := by
    cases j.mp u with
    | refl => exact ⟨v,e⟩
    | tail _ a => exact ⟨a.1.2.1,a.2.2⟩
  have w := j.mpr (Relation.ReflTransGen.refl (a := x))
  refine ⟨S,⟨⟨x,w⟩,fun _ u => (h u).1,disjoint_right.mpr fun _ u => (h u).2,?_,?_⟩,w⟩
  · intro i u k r
    exact or_iff_not_imp_left.mpr fun l =>
      j.mpr ((j.mp u).tail ⟨r,(h u).2,l⟩)
  · intro i u k r
    exact (Relation.ReflTransGen.stdSymm.symm _ _ (j.mp u)).trans (j.mp r)

variable {P}

theorem Component.stays (s : P.Component D S) (u : x ∈ S) (a : P.avoids D x y) : y ∈ S := by
  induction a with
  | refl => exact u
  | tail _ e ih => exact (s.next _ ih _ e.1).resolve_left e.2.2

theorem Component.touches (s : P.Component D S) (m : D ∈ P.blocks) :
    Packing.touches P.G D S := by
  obtain ⟨x,a⟩ := s.inhabited
  obtain ⟨y,b⟩ := P.exists_in m
  have p := P.conn x y (s.sub _ a) (P.identify m b).1
  suffices y ∈ S ∨ Packing.touches P.G D S from
    this.resolve_left (disjoint_left.mp s.away b)
  clear b
  induction p with
  | refl => exact .inl a
  | @tail u v _ e ih =>
    rcases ih with l|l
    · exact (s.next _ l _ e).symm.imp_right (fun z => ⟨_,z,_,l,e.2.2.symm⟩)
    · exact .inr l

def rim (P : Setup n) (D S : Finset (Fin n)) :=
  D.filter fun x => ∃ y ∈ S, P.G.Adj x y

theorem Component.small (s : P.Component D S) (d : D ∈ P.blocks) :
    (P.rim D S).card < P.h := by
  obtain ⟨a,_,rfl⟩ := P.represent.mp d
  let p := P.palette a
  have o (x) (v : x ∈ S) : p.outside x :=
    P.outside_iff.mpr ⟨s.sub _ v,disjoint_right.mp s.away v⟩
  have k := p.boundary P.eg P.hh P.tall (· ∈ S) (· ∈ P.rim (P.part a) S)
    (fun _ m => P.fixed_iff.mpr (mem_filter.mp m).1) o (fun _ m => (mem_filter.mp m).2)
    (fun _ u _ v => Relation.ReflTransGen.mono (fun i j l =>
      ⟨P.outside_iff.mpr ⟨l.1.1,l.2.1⟩,P.outside_iff.mpr ⟨l.1.2.1,l.2.2⟩,l.1.2.2⟩)
      _ _ (s.path _ u _ v))
  simpa only [← Packing.number,filter_mem_eq_inter,univ_inter] using k

end Setup

end GIE.Seeds
