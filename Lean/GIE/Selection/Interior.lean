module

public import GIE.Triples.Compute
public import GIE.Anchors.Digits
public import GIE.Closure.Trim
public import GIE.Cores.Transfer

@[expose] public section

/-! # The interior closure is computed on the induced graph alone -/

noncomputable section
namespace GIE.Selection

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Arrays GIE.Lift GIE.Anchors
open scoped Classical

variable {n b t k : ℕ} {A B : Piece n} {p : Maps n} {x y : Fin n}

def bare (A : Piece n) : Cut n := ⟨A,A.mark,le_rfl,A.sub⟩
def χ (A : Piece n) (x y) := Codec.nat.put (Triples.pairColor (bare A) x y)
def dial (A : Piece n) := Triples.dial (bare A)
def W (A : Piece n) : SimpleGraph (Subtype A.interior) := A.graph.induce {x | A.interior x}

def arc (A : Piece n) (x y : Fin n) :=
  if A.interior x ∧ A.interior y then colors (tag A.graph (χ A) x y) else []

def initial (A : Piece n) (a : Code n k) : Scene n where
  color x := colors (A.mark x,A.interior x,χ A x x,ink a x)
  seed _ := False
  arc := arc A

def localColor (A : Piece n) (x y : Subtype A.interior) := χ A x y

theorem pad (A : Piece n) :
    Padding A.interior (arc A) (tag (W A) (localColor A)) := by
  constructor
  · intro x y z w
    simp only [arc,x.property,y.property,z.property,w.property,and_self,ite_true,
      colors_injective.eq_iff,tag,Subtype.val_inj,localColor]
    rfl
  · intro x y z h
    simp [arc,h]

theorem interior_domain (A : Piece n) (a : Code n k) (t : ℕ) (x : Subtype A.interior) :
    (initial A a).domain t x ↔ paired (W A) (localColor A) t
      (fun y => support a y.val) x := by
  apply (pad A).closure (c := (initial A a).color) (d := fun y => localColor A y y)
  · intro u v h
    exact Iff.of_eq (congrArg (fun s => s.2.1) (colors_injective h))
  · intro u v
    simp [Closure.start,initial,colors_injective.eq_iff,ink_eq,localColor,
      u.property,v.property,u.property.2,v.property.2,Subtype.val_inj]

theorem included (h : amount A.mark ≤ t) (a : Code n k) :
    A.mark ≤ (initial A a).domain t := by
  intro x v
  apply small
  apply le_trans _ h
  apply subset
  intro z w
  have e := colors_injective (show (initial A a).color x = (initial A a).color z from
    (below _ _ _ _ _ _ _ w).1)
  exact (Iff.of_eq (congrArg Prod.fst e)).mp v

theorem bare_map (h : A.Iso B p) : (bare A).Transport (bare B) p := ⟨h,h.mark⟩

theorem initial_moves (h : A.Iso B p) (a : Code n k) :
    (initial A (move p a)).Matches (initial B a) p := by
  have e (u v) : χ B u v = χ A (p u) (p v) :=
    congrArg Codec.nat.put (Triples.pair_move (bare_map h) u v)
  refine ⟨fun x => ?_,fun _ => Iff.rfl,fun x y => ?_⟩
  · simp only [initial,h.mark x,h.interior x,e x x,ink_move p a x]
  · simp only [initial,arc,h.interior x,h.interior y]
    split
    · next w => simp only [tag,p.injective.eq_iff,h.edge x y w.1.1 w.2.1,e x y,e y x]
    · rfl

end GIE.Selection
