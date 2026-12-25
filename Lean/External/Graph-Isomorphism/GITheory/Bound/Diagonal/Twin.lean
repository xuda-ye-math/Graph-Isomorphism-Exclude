module
public import Mathlib.Logic.Equiv.Fin.Basic

public import GITheory.Bound.Diagonal.Grouping
public import GITheory.Bound.Linked.Linkage
public import GITheory.Bound.Linked.Bound

@[expose] public section

/-!
# Two actions on the same row domains

The pair subgroup can have arbitrary correlations between the
two actions. Both transport the row domains through the same top.
Use disjoint copies to compare the kernels and a square to encode
the agreement constraints.
-/

namespace GI.Faithful.Linked

structure Twin (G Q : Type*) [Group G] [Group Q] (k n : ℕ) where
  top : G →* Q
  rows : RightAction Q (Fin k)
  side : Fin 2 → RightAction G (Fin n)
  fiber : Fin k → Set (Fin n)
  moves : ∀ r g i x, x ∈ fiber i → (side r).act x g ∈ fiber (rows.act i (top g))

namespace Twin

variable {G Q : Type*} [Group G] [Group Q] {k n : ℕ} (B : Twin G Q k n)

abbrev tag {m : ℕ} (r : Fin 2) (x : Fin m) := finProdFinEquiv (r,x)

abbrev pair (x y : Fin n) := finProdFinEquiv (x,y)

def copies {m : ℕ} (ρ : Fin 2 → RightAction G (Fin m)) : RightAction G (Fin (2*m)) where
  act z g :=
    let v := finProdFinEquiv.symm z
    tag v.1 ((ρ v.1).act v.2 g)
  act_one z := by simp only [RightAction.act_one,tag,Prod.mk.eta,Equiv.apply_symm_apply]
  act_mul z g h := by simp only [tag,Equiv.symm_apply_apply,RightAction.act_mul]

theorem copies_act {m : ℕ} (ρ : Fin 2 → RightAction G (Fin m)) (r : Fin 2)
    (x : Fin m) (g : G) :
    (copies ρ).act (tag r x) g = tag r ((ρ r).act x g) := by
  simp only [copies,tag,Equiv.symm_apply_apply]

def sides : System G Q (Fin (2*k)) (Fin (2*n)) where
  top := B.top
  rows := copies fun _ => B.rows
  points := copies B.side
  fiber j := {y | ∃ r i x, j = tag r i ∧ y = tag r x ∧ x ∈ B.fiber i}
  moves := by
    rintro g _ _ ⟨r,i,x,rfl,rfl,hx⟩
    rw [copies_act,copies_act]
    exact ⟨_,_,_,rfl,rfl,B.moves r g i x hx⟩

theorem side_row (r : Fin 2) (i : Fin k) (g : G) (hg : B.top g = 1) :
    g ∈ B.sides.rowKernel (tag r i) ↔ ∀ x ∈ B.fiber i, (B.side r).act x g = x := by
  constructor
  · intro h x hx
    have he := h.2 (tag r x) ⟨r,i,x,rfl,rfl,hx⟩
    change (copies B.side).act _ _ = _ at he
    rw [copies_act] at he
    exact congrArg Prod.snd (finProdFinEquiv.injective he)
  intro h
  refine ⟨hg,?_⟩
  rintro _ ⟨s,j,x,he,rfl,hx⟩
  have hh : (r,i) = (s,j) := finProdFinEquiv.injective he
  cases hh
  exact (copies_act _ _ _ _).trans (congrArg (tag r) (h x hx))

def grid : RightAction G (Fin (n*n)) where
  act z g :=
    let v := finProdFinEquiv.symm z
    pair ((B.side 0).act v.1 g) ((B.side 1).act v.2 g)
  act_one z := by simp only [RightAction.act_one,pair,Prod.mk.eta,Equiv.apply_symm_apply]
  act_mul z g h := by simp only [pair,Equiv.symm_apply_apply,RightAction.act_mul]

theorem grid_act (x y : Fin n) (g : G) :
    B.grid.act (pair x y) g = pair ((B.side 0).act x g) ((B.side 1).act y g) := by
  simp only [grid,pair,Equiv.symm_apply_apply]

def square : System G Q (Fin k) (Fin (n*n)) where
  top := B.top
  rows := B.rows
  points := B.grid
  fiber i := {z | ∃ x ∈ B.fiber i, ∃ y ∈ B.fiber i, z = pair x y}
  moves := by
    rintro g i _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,B.moves 0 g i x hx,_,B.moves 1 g i y hy,B.grid_act x y g⟩

end Twin
end GI.Faithful.Linked
