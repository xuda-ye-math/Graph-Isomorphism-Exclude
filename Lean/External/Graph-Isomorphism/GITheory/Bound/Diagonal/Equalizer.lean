module

public import GITheory.Bound.Diagonal.Bounds

@[expose] public section

/-!
# Diagonal tests after arbitrary target bijections

Each side can be shifted by its own final representative. The
test returns all group elements on which the shifted actions agree
on the union of the active fibers.
-/

namespace GI.Faithful.Linked.Twin

variable {G Q : Type*} [Group G] [Group Q] {k n : ℕ} (B : Twin G Q k n)
    (u v : Equiv.Perm (Fin n))

def shifted (z : Fin (n*n)) :=
  decide (u (finProdFinEquiv.symm z).1 = v (finProdFinEquiv.symm z).2)

theorem shifted_pair (x y : Fin n) :
    shifted u v (pair x y) = decide (u x = v y) := by
  simp only [shifted,pair,Equiv.symm_apply_apply]

def equalizer : Set G :=
  {g | ∀ i x, x ∈ B.fiber i → u ((B.side 0).act x g) = v ((B.side 1).act x g)}

theorem equalizer_exact :
    B.square.solutions (mark n) (shifted u v) = B.equalizer u v := by
  ext g
  constructor
  · intro h i x hx
    have he := h i (pair x x) ⟨x,hx,x,hx,rfl⟩
    change _ = shifted _ _ (B.grid.act _ _) at he
    rw [B.grid_act,marked,shifted_pair] at he
    exact of_decide_eq_true (he.symm.trans (decide_eq_true rfl))
  rintro h i _ ⟨x,hx,y,hy,rfl⟩
  change _ = shifted _ _ (B.grid.act _ _)
  rw [marked,B.grid_act,shifted_pair,h i x hx]
  have he : (B.side 1).act x g = (B.side 1).act y g ↔ x = y :=
    ((B.side 1).actEquiv g).injective.eq_iff
  simp only [v.injective.eq_iff,he]

theorem total_equalizer (h : ∀ x, ∃ i, x ∈ B.fiber i) :
    B.equalizer u v =
      {g | ∀ x, u ((B.side 0).act x g) = v ((B.side 1).act x g)} := by
  ext g
  constructor
  · intro hg x
    obtain ⟨i,hi⟩ := h x
    exact hg i x hi
  exact fun hg _ x _ => hg x

end GI.Faithful.Linked.Twin
