module

public import GITheory.Bound.Diagonal.Twin

@[expose] public section

/-!
# From kernel classes to linked square rows

Fixing every diagonal point of a row detects silence on both sides.
Preserving the binary diagonal color forces their values to agree.
Consequently any grouping of the disjoint side actions with equal
row kernels and independent grouped parts gives a linkage.
-/

namespace GI.Faithful.Linked.Twin

variable {G Q J : Type*} [Group G] [Group Q] {k n : ℕ} (B : Twin G Q k n)

def mark (n : ℕ) (i : Fin (n*n)) := diagonalColor (finProdFinEquiv.symm i)

theorem marked (x y : Fin n) : mark n (pair x y) = decide (x = y) := by
  rw [mark,pair,Equiv.symm_apply_apply]
  rfl

theorem transparent (x : Fin n) (g : G) :
    B.grid.act (pair x x) g = pair x x ↔
      (B.side 0).act x g = x ∧ (B.side 1).act x g = x := by
  rw [B.grid_act,pair,pair,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]

theorem fixed_iff (i : Fin k) (g : G) :
    (∀ x ∈ B.square.fiber i, B.square.points.act x g = x) ↔
      (∀ x ∈ B.fiber i, (B.side 0).act x g = x) ∧
        ∀ x ∈ B.fiber i, (B.side 1).act x g = x := by
  constructor
  · intro h
    have hf (x : Fin n) (hx : x ∈ B.fiber i) :=
      (B.transparent x g).mp (h (pair x x) ⟨x,hx,x,hx,rfl⟩)
    exact ⟨fun x hx => (hf _ hx).1,fun x hx => (hf _ hx).2⟩
  rintro ⟨h,h'⟩ _ ⟨x,hx,y,hy,rfl⟩
  exact (B.grid_act _ _ _).trans (congrArg₂ pair (h x hx) (h' y hy))

theorem agrees (i : Fin k) (g : G) (h : B.square.holds (mark n) (mark n) i g)
    (x : Fin n) (hx : x ∈ B.fiber i) : (B.side 0).act x g = (B.side 1).act x g := by
  have he := h (pair x x) ⟨x,hx,x,hx,rfl⟩
  change _ = mark n (B.grid.act _ _) at he
  rw [B.grid_act,marked,marked] at he
  exact of_decide_eq_true (he.symm.trans (decide_eq_true rfl))

variable (A : Grouping B.sides J)

def parts : Parts B.square.rows J where
  action := A.action
  left i := A.label (tag 0 i)
  right i := A.label (tag 1 i)
  left_eq i q := by
    have he := A.coherent (tag 0 i) q
    change A.label ((copies (fun _ => B.rows)).act _ _) = _ at he
    rwa [copies_act] at he
  right_eq i q := by
    have he := A.coherent (tag 1 i) q
    change A.label ((copies (fun _ => B.rows)).act _ _) = _ at he
    rwa [copies_act] at he

def linkage (h : A.grouped.Independent) :
    Linkage (S := B.square) (B.parts A) (mark n) where
  silent := A.grouped.rowKernel
  split := A.split h
  trivial i g hg := by
    rw [B.fixed_iff,← B.side_row 0 i g hg,← B.side_row 1 i g hg,
      ← A.same_kernel,← A.same_kernel]
    constructor
    · exact fun hs => ⟨hs _ (Or.inl rfl),hs _ (Or.inr rfl)⟩
    rintro ⟨hl,hr⟩ p (rfl | rfl)
    · exact hl
    exact hr
  propagates i g hg he := by
    change g ∈ A.grouped.rowKernel (A.label (tag 0 i)) ↔
      g ∈ A.grouped.rowKernel (A.label (tag 1 i))
    rw [A.same_kernel,A.same_kernel,B.side_row _ _ _ hg,B.side_row _ _ _ hg]
    exact ⟨fun h x hx => (B.agrees i g he x hx).symm.trans (h x hx),
      fun h x hx => (B.agrees i g he x hx).trans (h x hx)⟩

end GI.Faithful.Linked.Twin
