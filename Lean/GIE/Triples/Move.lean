module

public import GIE.Triples.Stable

@[expose] public section

/-! # A marked isomorphism preserves the ordered diagonal classes -/

noncomputable section
namespace GIE.Triples

open GI GI.RAM.First.Image GIE.Pieces GIE.Boundary GIE.Closure Equiv
open GIE.Saturation (index rank_lt rank_eq index_le transfer)

variable {n : ℕ} {A B : Cut n} {p : Maps n}

variable {c d : Dye n}

def Moved (p : Maps n) (c d : Dye n) :=
  ∀ x y z, d (x,y,z) = c (p x,p y,p z)

theorem Moved.freq (w : Moved p c d) (h : A.Transport B p)
    (x y z : Fin n) (a b u : ℕ) :
    freq B d (x,y,z) a b u = freq A c (p x,p y,p z) a b u :=
  through p fun r => by simp only [h.rest r,w r y z,w x r z,w x y r]

theorem Moved.key (w : Moved p c d) (h : A.Transport B p)
    (x y z : Fin n) (i j : ℕ) :
    key B j d (x,y,z) i = key A j c (p x,p y,p z) i := by
  simp only [Triples.key,initial,h.rest x,h.rest y,h.rest z,p.injective.eq_iff,
    Saturation.moves_edge h x y,Saturation.moves_edge h x z,Saturation.moves_edge h y z,
    w x y z,w.freq h x y z]

theorem Moved.next (w : Moved p c d) (h : A.Transport B p) (j : ℕ) :
    Moved p (refineAt A j c) (refineAt B j d) := by
  intro x y z
  apply transfer (r := profile B j d) (s := profile A j c) (p.prodCongr (p.prodCongr p))
  intro u
  exact congrArg toLex (funext fun i => w.key h u.1 u.2.1 u.2.2 i.val j)

theorem moved (h : A.Transport B p) : Moved p (stable A) (stable B) := by
  suffices ∀ i, Moved p (series A i) (series B i) from this _
  intro i
  induction i with
  | zero => exact Moved.next (c := fun _ => 0) (d := fun _ => 0) (fun _ _ _ => rfl) h 0
  | succ i ih => exact ih.next h 1

theorem pair_move (h : A.Transport B p) (x y) :
    pairColor B x y = pairColor A (p x) (p y) := moved h x y y

theorem dial_move (h : A.Transport B p) (x) : dial B x = dial A (p x) := moved h x x x

end GIE.Triples
