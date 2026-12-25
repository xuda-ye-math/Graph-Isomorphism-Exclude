module

public import GIE.Selection.Tuples

@[expose] public section

/-! # Class choice depends on the least qualifying color, never on enumeration order -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Arrays GIE.Lift GIE.Anchors
open scoped Classical

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n} {x y : Fin n}

theorem exists_chosen (h : ∃ x, good A t k x) : ∃ x, chosen A t k x := by
  let s := Finset.univ.filter (good A t k)
  have e : s.Nonempty := by
    obtain ⟨x,q⟩ := h
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩
  obtain ⟨x,w,y⟩ := Finset.exists_min_image s (dial A) e
  exact ⟨x,(Finset.mem_filter.mp w).2,fun z v => y _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩)⟩

theorem same_class (h : chosen A t k x) :
    chosen A t k y ↔ A.interior y ∧ dial A y = dial A x := by
  refine ⟨fun w => ⟨w.1.1,le_antisymm (w.2 x h.1) (h.2 y w.1)⟩,?_⟩
  rintro ⟨v,e⟩
  unfold chosen good
  rw [e]
  exact ⟨⟨v,h.1.2⟩,h.2⟩

theorem sends (h : A.Iso B p) (w : good B t k x) : good A t k (p x) := by
  obtain ⟨u,a,v⟩ := w
  refine ⟨(h.interior x).mpr u,move p a,?_⟩
  intro y
  obtain ⟨z,rfl⟩ := p.surjective y
  have m := initial_moves h a
  have e (i) : dial B i = dial A (p i) := Triples.dial_move (bare_map h) i
  rw [← e,← e,h.interior]
  exact fun f g => (equivariant (A := (initial B a).seed)
    (B := (initial A (move p a)).seed) (c := (initial B a).color) (d := (initial A (move p a)).color)
    (L := (initial B a).arc) (M := (initial A (move p a)).arc) p m.color m.arc m.seed t z).mp
      (v z f g)

theorem good_map (h : A.Iso B p) (t k : ℕ) (x : Fin n) :
    good B t k x ↔ good A t k (p x) :=
  ⟨sends h,fun w => by simpa using sends h.symm w⟩

theorem invariant (h : A.Iso B p) (t k : ℕ) :
    MapsTo (chosen A t k) (chosen B t k) p := by
  intro x
  unfold chosen
  rw [← good_map h]
  refine and_congr_right fun _ => ?_
  conv_lhs => rw [← p.forall_congr_right]
  simp only [← good_map h,dial,← Triples.dial_move (bare_map h)]

def seeds (A : Piece n) (t k : ℕ) : Mark n := fun x => A.mark x ∨ chosen A t k x

end GIE.Selection
