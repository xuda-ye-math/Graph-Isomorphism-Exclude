module

public import GIE.Packing.Assembly

@[expose] public section

/-! # Extending a system along an unbranched region -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

variable [Fintype V]

omit [DecidableEq V] in
theorem initial (m : Matching (port G.Adj A W B) X Y)
    (h : z ∈ m.trail x) (a : z ∈ A) : z = x := by
  induction m.mem.mp h with
  | refl => rfl
  | @tail u v c l ih =>
    obtain ⟨d,rfl⟩ := l
    rcases m.legal _ d with e | e
    · exact e.trans (ih (m.mem.mpr c) (e ▸ a))
    · exact (e.2.2.2.1 a).elim

theorem attach (p : Band G.Adj t A W B) (w : W ∩ S ⊆ B)
    (u : X ⊆ A) (l : Link (port G.Adj A W B) X Y)
    (s : Supplies G B S D Y) : Supplies G A (W ∪ S) D X := by
  obtain ⟨m⟩ := l.matching
  obtain ⟨f,v,d⟩ := s
  have e : ∀ i, ∃ y, i ∈ X → y ∈ Y ∧ y ∈ m.trail i := by
    intro i
    by_cases a : i ∈ X
    · obtain ⟨z,b,c⟩ := m.arrives a
      exact ⟨z,fun _ => ⟨b,m.mem.mpr c⟩⟩
    · exact ⟨i,fun h => (a h).elim⟩
  choose endAt he using e
  have sub (i) (hi : i ∈ X) : m.trail i ⊆ W :=
    m.along (p.initial.1 (u hi)) (fun _ _ h => h.2.1)
  have arrive (i) (hi : i ∈ X) : Fan G B S D (endAt i) (f (endAt i)) :=
    v _ (he _ hi).1
  have meet (i) (hi : i ∈ X) (j) (hj : j ∈ X) (a : i ≠ j) :
      Disjoint (m.trail i) (f (endAt j)) := by
    refine disjoint_left.mpr fun z hz r => ?_
    have t := (arrive j hj).only r (w (mem_inter.mpr ⟨sub i hi hz,(arrive j hj).sub r⟩))
    exact disjoint_left.mp (m.disjoint hi hj a) (t ▸ hz) (he _ hj).2
  refine ⟨fun i => m.trail i ∪ f (endAt i),?_,?_⟩
  · intro i hi
    have b := arrive i hi
    refine ⟨mem_union_left _ m.start,union_subset_union (sub i hi) b.sub,?_,?_⟩
    · intro z hz c
      rcases mem_union.mp hz with g|g
      · exact initial m g c
      have r := b.only g (w (mem_inter.mpr ⟨p.initial.1 c,b.sub g⟩))
      exact initial m (r.symm ▸ (he i hi).2) c
    · intro C a
      obtain ⟨y,q,r⟩ := b.hit _ a
      exact ⟨y,q,(m.inside (fun _ _ h => h.2.2.2.2) (he _ hi).2).connect r⟩
  · intro i hi j hj a
    have r := m.disjoint hi hj a
    have ne : endAt i ≠ endAt j := fun c => disjoint_left.mp r (c ▸ (he i hi).2) (he _ hj).2
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨r,meet i hi j hj a⟩,
       disjoint_union_right.mpr ⟨(meet j hj i hi a.symm).symm,d _ (he _ hi).1 _ (he _ hj).1 ne⟩⟩

theorem Scheme.stem (s : Scheme G B S D t j) (p : Band G.Adj t A W B) (ht : 0 < t)
    (w : W ∩ S ⊆ B) : Scheme G A (W ∪ S) D t (j+1) := by
  obtain ⟨f,a,b⟩ := s
  refine ⟨_,a.prepend p ht,?_⟩
  rintro X ⟨u,Y,h,l⟩
  exact attach p w u l (b Y h)

end GIE.Packing
