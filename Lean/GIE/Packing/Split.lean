module

public import GIE.Packing.Branch
public import GIE.Packing.Stem

@[expose] public section

/-! # Controlling the shared root at a split -/

noncomputable section
namespace GIE.Packing

open Finset GIE.Flow
open scoped Classical
variable {V : Type} [DecidableEq V] {G : SimpleGraph V}
variable {A B C S T W X Y Z : Finset V} {x y z : V} {j k t : ℕ}
variable {D E F L M : Finset (Finset V)}

theorem Network.apart (v : Network G M t) (s : L ⊆ M) (a : A ∈ M)
    (r : A ∉ L) (w : W ∩ region M ⊆ A) : Disjoint W (region L) := by
  apply disjoint_left.mpr
  intro x h z
  obtain ⟨B,b,y⟩ := mem_region.mp z
  have e := v.unique B (s b) A a x y (w (mem_inter.mpr ⟨h,inside (s b) y⟩))
  exact r (e ▸ b)

theorem Network.pieces (v : Network G M t) (s : L ⊆ M) :
    Disjoint (region L) (region (M \ L)) := by
  apply disjoint_left.mpr
  intro x p q
  obtain ⟨A,a,h⟩ := mem_region.mp p
  obtain ⟨B,b,u⟩ := mem_region.mp q
  have e := v.unique A (s a) B (mem_sdiff.mp b).1 x h u
  exact (mem_sdiff.mp b).2 (e ▸ a)

theorem Branch.sizes (s : Branch G M D A B L) (u : A ∈ M) :
    L ⊂ M ∧ M \ L ⊂ M := by
  refine ⟨(ssubset_iff_of_subset s.sub).mpr ⟨A,u,s.omitBase⟩,?_⟩
  exact sdiff_ssubset s.sub ⟨_,s.part.base⟩

theorem Branch.append (r : Branch G M D A B L) (v : Network G M t) (a : A ∈ M)
    (w : W ∩ region M ⊆ A) (p : Band G.Adj t C W A) :
    Band G.Adj t C (W ∪ B) B ∧ (W ∪ B) ∩ region L ⊆ B := by
  have d := v.apart r.sub a r.omitBase w
  have b := r.sub r.part.base
  refine ⟨p.add (d.mono_right (inside r.part.base)) (v.large B b) (v.feed _ a _ b r.step),?_⟩
  intro i h
  obtain ⟨e,u⟩ := mem_inter.mp h
  exact (mem_union.mp e).resolve_left fun k => disjoint_left.mp d k u

theorem Branch.merge (r : Branch G M D A B L) (v : Network G M t) (a : A ∈ M)
    (f : Scheme G A (A ∪ B ∪ region L) (D ∩ L) t j)
    (g : Scheme G A (A ∪ region (M \ L)) (D \ L) t k) :
    Scheme G A (region M) D t (j+k) := by
  have b := inside r.part.base
  have m : (A ∪ B ∪ region L) ∩ (A ∪ region (M \ L)) ⊆ A := by
    intro x hx
    obtain ⟨y,z⟩ := mem_inter.mp hx
    by_contra h
    have q := (mem_union.mp z).resolve_left h
    apply disjoint_left.mp (v.pieces r.sub) _ q
    exact (mem_union.mp y).elim (fun i => b ((mem_union.mp i).resolve_left h)) id
  have u := f.join g m
  rw [show D ∩ L ∪ D \ L = D from by simp] at u
  have h := inside a
  exact u.mono (union_subset (union_subset (union_subset h (b.trans (region_mono r.sub)))
    (region_mono r.sub)) (union_subset h (region_mono sdiff_subset))) le_rfl

end GIE.Packing
