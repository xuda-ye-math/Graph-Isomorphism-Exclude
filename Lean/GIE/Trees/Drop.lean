module

public import GIE.Trees.Tree

@[expose] public section

/-! # Two graph-theoretic inputs suffice for strict descent -/

noncomputable section
namespace GIE.Trees

open GI GIE.Boundary GIE.Pieces GIE.Cores GIE.Closure Equiv

variable {n b t : ℕ} {x i j : Fin n}

open GIE.Saturation

def Connected (C : Cut n) := ∀ x y, C.rest x → C.rest y → C.joined x y

/-- Ordinary color refinement on an induced subgraph. Inactive ambient
points have a different initial color. -/
def BoundaryBound (h b t : ℕ) :=
  ∀ (n : ℕ) (C : Cut n), ExcludesCliqueSubdivision C.piece.graph h →
    ∀ S : Mark n, S ≤ C.piece.inside →
    (∀ x, C.core x ↔ C.piece.inside x ∧ cl C.piece.inside (link C.piece) t S x) →
    ∀ j, amount (C.rim j) ≤ b

/-- A combinatorial statement about coherent pair colors on a nonempty
connected remainder. There is no chosen order on the colors. -/
def SeedClass (h t : ℕ) :=
  ∀ (n : ℕ) (C : Cut n), ExcludesCliqueSubdivision C.piece.graph h →
    (∃ x, C.rest x) → Connected C →
    ∀ c : Palette n, Coherent C t c → ∃ x, good C t c x

variable {G : Ink n} {h : ℕ}

theorem strict_child (C : Cut n) (j : Fin n)
    (r : amount (C.rim j) ≤ b) (s : amount C.core ≤ b → ¬Connected C) :
    amount (C.child j).inside < amount C.piece.inside := by
  by_contra! a
  have f : C.piece.inside ≤ (C.child j).inside := by
    intro x hx
    exact Classical.byContradiction fun l => a.not_gt (strict (C.child_inside j) hx l)
  have v : C.core ≤ C.rim j :=
    fun x v => (f _ (C.sub _ v)).resolve_left (fun e => e.1.2 v)
  have q (x) (hx : C.rest x) : C.tag x = j :=
    ((f _ hx.1).resolve_right (fun e => hx.2 e.1)).2
  exact s ((subset v).trans r) fun x y hx hy => Cut.tag_eq.mp ((q x hx).trans (q y hy).symm)

theorem structural (a : BoundaryBound h b t) (s : SeedClass h t)
    (g : ExcludesCliqueSubdivision G.graph h) : G.Drops b t := by
  intro d _
  let A := d.draw G
  let D := prior A b t
  let C := core A b t
  have r : ∀ i, amount (C.rim i) ≤ b := by
    apply a n C g (seeds t D)
    · rintro x (w|w)
      · exact D.property.2 _ w
      · exact w.1.1.1
    · exact fun _ => Iff.rfl
  refine ⟨r,fun j u => strict_child C j (r j) ?_⟩
  intro l conn
  exact empty (A := A) (b := b) (t := t) l
    (s n C g ⟨j,u.1⟩ conn _ (coherent C t))

theorem large (G : Ink n) (b : ℕ) (ht : n ≤ t) : G.Drops b t := by
  intro d _
  have e (x : Fin n) : ¬ (d.hull G b t 0).first x := by
    intro u
    exact u.1.2 (by rw [Area.hull,route_zero,full _ _ ht]; exact u.1.1)
  refine ⟨fun i => ?_,fun i v => (e i v).elim⟩
  have a : (d.hull G b t 0).rim i = fun _ => False :=
    funext fun _ => propext (iff_of_false (fun r => e i (Cut.rim_live r)) id)
  rw [a]
  simp [amount]

end GIE.Trees
