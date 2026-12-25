module

public import GIE.Flow.Matching
public import GIE.Model.Graphs

@[expose] public section

/-! # Paths with an explicit region containing their vertices -/

noncomputable section
namespace GIE.Flow

open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V}
variable {A B S T U X Y : Finset V} {u v x y z : V}

def Inside (G : SimpleGraph V) (S : Finset V) (x y : V) :=
  ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∈ S

namespace Inside

theorem refl (a : x ∈ S) : Inside G S x x := ⟨.nil,by simpa using a⟩

theorem edge (h : G.Adj x y) (a : x ∈ S) (b : y ∈ S) : Inside G S x y :=
  ⟨.cons h .nil,by simp [a,b]⟩

theorem left (p : Inside G S x y) : x ∈ S := by
  obtain ⟨w,hw⟩ := p
  exact hw _ w.start_mem_support

theorem right (p : Inside G S x y) : y ∈ S := by
  obtain ⟨w,hw⟩ := p
  exact hw _ w.end_mem_support

theorem symm (p : Inside G S x y) : Inside G S y x := by
  obtain ⟨w,hw⟩ := p
  exact ⟨w.reverse,fun _ a => hw _ (by simpa using a)⟩

theorem mono (p : Inside G S x y) (h : S ⊆ T) : Inside G T x y := by
  obtain ⟨w,hw⟩ := p
  exact ⟨w,fun _ a => h (hw _ a)⟩

theorem trans (p : Inside G S x y) (q : Inside G S y z) : Inside G S x z := by
  obtain ⟨w,hw⟩ := p
  obtain ⟨a,ha⟩ := q
  exact ⟨w.append a,fun _ h => (SimpleGraph.Walk.mem_support_append_iff w a).mp h |>.elim
    (hw _) (ha _)⟩

theorem connect [DecidableEq V] (p : Inside G S x y) (q : Inside G T y z) : Inside G (S ∪ T) x z :=
  (p.mono subset_union_left).trans (q.mono subset_union_right)

end Inside

variable [Fintype V] {R : V → V → Prop}

namespace Matching

variable (m : Matching R X Y)

def trail (x : V) := univ.filter (m.reaches x)

@[simp] theorem mem : z ∈ m.trail x ↔ m.reaches x z := by simp [trail]

theorem start : x ∈ m.trail x := (m.mem).mpr .refl

theorem disjoint (a : x ∈ X) (b : y ∈ X) (e : x ≠ y) :
    Disjoint (m.trail x) (m.trail y) :=
  disjoint_left.mpr fun _ u v => e (m.separate a b (m.mem.mp u) (m.mem.mp v))

theorem along (s : x ∈ S) (t : ∀ ⦃u v⦄, R u v → v ∈ S) : m.trail x ⊆ S := by
  intro y hy
  induction m.mem.mp hy with
  | refl => exact s
  | @tail u v h a ih =>
    obtain ⟨c,rfl⟩ := a
    rcases m.legal _ c with e | e
    · rw [e]; exact ih (m.mem.mpr h)
    · exact t e

theorem inside (s : ∀ ⦃u v⦄, R u v → G.Adj u v) (h : y ∈ m.trail x) :
    Inside G (m.trail x) x y := by
  induction m.mem.mp h with
  | refl => exact .refl m.start
  | @tail u v a b ih =>
    obtain ⟨c,rfl⟩ := b
    rcases m.legal _ c with e | e
    · rw [e]; exact ih (m.mem.mpr a)
    · exact (ih (m.mem.mpr a)).trans (.edge (s e) (m.mem.mpr a) h)

end Matching

end GIE.Flow
