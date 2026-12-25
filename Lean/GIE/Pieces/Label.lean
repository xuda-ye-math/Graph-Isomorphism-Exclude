module

public import GIE.Pieces.Fibers
public import GIE.Lists.Run

@[expose] public section

/-! # Three Boolean rows test the distinguished point, its core edges and the attachment -/

noncomputable section
namespace GIE.Pieces.Cut

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

variable {A B : Cut n} {p q : Maps n} {x y i j : Fin n}

open GI.RAM.First.Labels GIE.Arrays GIE.Lift

open scoped Classical in
def hue (A : Cut n) (i : Fin n) := if A.core i then A.piece.color i else []

def tone (A : Cut n) (i : Fin n) :=
  pair (binary (A.core i)) (pair (binary (A.first i))
    (pair (binary (A.piece.mark i)) (A.hue i)))

def near (A : Cut n) (i : Fin n) : Mark n :=
  fun x => A.core i ∧ A.core x ∧ A.piece.graph.Adj i x

def rows (A : Cut n) (i : Fin n) (r : Fin 3) (x : Fin n) :=
  (r = 0 ∧ A.core i ∧ i = x) ∨ (r = 1 ∧ A.near i x) ∨ (r = 2 ∧ A.rim i x)

def label (A : Cut n) (i : Fin n) : Label (3*n) := (stamp (A.rows i),A.tone i)

structure Related (A B : Cut n) (p : Maps n) (i j : Fin n) : Prop where
  core : A.core i ↔ B.core j
  first : A.first i ↔ B.first j
  mark : A.piece.mark i ↔ B.piece.mark j
  color : B.core j → A.piece.color i = B.piece.color j
  head : B.core j → i = p j
  near : MapsTo (A.near i) (B.near j) p
  rim : MapsTo (A.rim i) (B.rim j) p

theorem Related.eq (h : Related A B p i j) : A.label i = act 3 p (B.label j) := by
  refine Prod.ext (stamp_map (P := A.rows i) (Q := B.rows j) (w := p) ?_) ?_
  · intro r x
    simp only [rows,h.near x,h.rim x,h.core]
    by_cases v : B.core j
    · rw [h.head v,p.injective.eq_iff]
    · simp [v]
  · change A.tone i = B.tone j
    simp only [tone,h.core,h.first,h.mark]
    by_cases v : B.core j
    · simp [hue,h.core.mpr v,v,h.color v]
    · simp [hue,v,mt h.core.mp v]

theorem related (e : A.label i = act 3 p (B.label j)) : Related A B p i j := by
  have t : A.tone i = B.tone j := congrArg Prod.snd e
  simp only [tone,pair_equal,binary_injective.eq_iff] at t
  let G r x := A.rows i r (p x)
  have a : stamp G = stamp (B.rows j) := by
    have v := stamp_map (P := A.rows i) (Q := G) (w := p) (fun _ _ => Iff.rfl)
    suffices H : (stamp G,B.tone j) = B.label j from congrArg Prod.fst H
    exact (act 3 p).injective (Prod.ext (v.symm.trans (congrArg Prod.fst e)) rfl :
      act 3 p (stamp G,B.tone j) = act 3 p (B.label j))
  refine ⟨Iff.of_eq t.1,Iff.of_eq t.2.1,Iff.of_eq t.2.2.1,?_,?_,?_,?_⟩
  · intro v
    simpa [hue,t.1,v] using t.2.2.2
  · intro v
    have f := (cell_equal a 0 j).mpr (show B.rows j 0 j from .inl ⟨rfl,v,rfl⟩)
    simpa [G,rows,t.1,v] using f
  · intro x
    simpa [G,rows] using cell_equal a 1 x
  · intro x
    simpa [G,rows] using cell_equal a 2 x

end GIE.Pieces.Cut
