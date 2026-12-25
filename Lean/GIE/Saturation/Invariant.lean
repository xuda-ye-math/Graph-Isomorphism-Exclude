module

public import GIE.Saturation.Algebra

@[expose] public section

/-! # Isomorphisms preserve the numerical names of the stable colors -/

noncomputable section
namespace GIE.Saturation

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv

variable {n t : ℕ} {A B : Cut n} {x y z u v : Fin n} {p : Maps n}

open Cut

variable {c d : Palette n}

def Moved (p : Maps n) (c d : Palette n) := ∀ x y, d x y = c (p x) (p y)

theorem Moved.group (w : Moved p c d) (h : Transport A B p) (x : Fin n) :
    group B d x = group A c (p x) :=
  Prod.ext (propext (h.core x).symm) (Prod.ext (propext (h.rest x).symm) (w _ _))

theorem Moved.reach (w : Moved p c d) (h : Transport A B p) (t : ℕ) (x y : Fin n) :
    reach B t d x y ↔ reach A t c (p x) (p y) :=
  equivariant (A := fun z => z = x) (B := fun z => z = p x) p (w.group h) w
    (fun _ => p.injective.eq_iff.symm) t y

theorem Moved.freq (w : Moved p c d) (x y : Fin n) (a b : ℕ) :
    freq d x y a b = freq c (p x) (p y) a b :=
  through p fun z => by rw [w x z,w z y]

theorem moves_edge (h : Transport A B p) (x y : Fin n) :
    B.edge x y ↔ A.edge (p x) (p y) := by
  simp only [Cut.edge,h.rest x,h.rest y]
  exact and_congr_right fun v => and_congr_right fun w => (h.iso.edge x y v.1 w.1).symm

theorem Moved.key (w : Moved p c d) (h : Transport A B p) (t : ℕ) (x y : Fin n) (i : ℕ) :
    key B t d x y i = key A t c (p x) (p y) i := by
  simp only [Saturation.key,dial,w x y,w y x,w x x,w y y,p.injective.eq_iff,
    moves_edge h x y,h.core x,h.rest x,w.reach h t x y,w.freq x y]

theorem Moved.next (w : Moved p c d) (h : Transport A B p) (t : ℕ) :
    Moved p (next A t c) (next B t d) := by
  intro x y
  apply transfer (r := profile B t d) (s := profile A t c) (p.prodCongr p)
  intro z
  exact congrArg toLex (funext fun i => w.key h t z.1 z.2 i.val)

theorem moved (h : Transport A B p) (t : ℕ) : Moved p (stable A t) (stable B t) := by
  suffices ∀ i, Moved p (series A t i) (series B t i) from this _
  intro i
  induction i with
  | zero => exact fun _ _ => rfl
  | succ i ih => exact ih.next h t

end GIE.Saturation
