module

public import GITheory.Table.Label.Local

@[expose] public section

/-!
# Copies of an action in different columns

Each column uses a homomorphism into the same acting group. Its
parent fibers are copies of the corresponding original fibers.
The number of points per fiber and the local order never increase.
-/

namespace GI.Tables.Label.Columns

variable {H P : Type} [Group H] [Group P] {n m a : ℕ}

abbrev tag (i : Fin a) (x : Fin n) : Fin (a * n) := finProdFinEquiv (i,x)

def column (y : Fin (a * n)) : Fin a := (finProdFinEquiv.symm y).1

def point (y : Fin (a * n)) : Fin n := (finProdFinEquiv.symm y).2

theorem column_tag (i : Fin a) (x : Fin n) : column (tag i x) = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,x))

theorem point_tag (i : Fin a) (x : Fin n) : point (tag i x) = x :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,x))

theorem tag_point (y : Fin (a * n)) : tag (column y) (point y) = y :=
  finProdFinEquiv.apply_symm_apply _

theorem tag_injective (i : Fin a) : Function.Injective (tag i : Fin n → Fin (a * n)) :=
  Function.LeftInverse.injective (point_tag i)

theorem exists_tag (y : Fin (a * n)) : ∃ i : Fin a, ∃ x : Fin n, tag i x = y :=
  ⟨_,_,tag_point y⟩

variable (φ : Fin a → P →* H) (ρ : RightAction H (Fin n))

def copies : RightAction P (Fin (a * n)) where
  act y g := tag (column y) (ρ.act (point y) (φ (column y) g))
  act_one y := by rw [map_one,ρ.act_one,tag_point]
  act_mul y g h := by rw [map_mul,ρ.act_mul,column_tag,point_tag]

theorem act (i : Fin a) (x : Fin n) (g : P) :
    (copies φ ρ).act (tag i x) g = tag i (ρ.act x (φ i g)) := by
  simp only [copies,column_tag,point_tag]

variable {ρ} {σ : RightAction H (Fin m)} (p : Layer ρ σ)

def parent (y : Fin (a * n)) := tag (column y) (p.parent (point y))

theorem parent_tag (i : Fin a) (x : Fin n) : parent p (tag i x) = tag i (p.parent x) := by
  rw [parent,column_tag,point_tag]

def layer : Layer (copies φ ρ) (copies φ σ) where
  parent := parent p
  covers y := by
    obtain ⟨i,j,rfl⟩ := exists_tag y
    obtain ⟨x,rfl⟩ := p.covers j
    exact ⟨tag i x,parent_tag p i x⟩
  respects y g := by
    obtain ⟨i,x,rfl⟩ := exists_tag y
    rw [act,parent_tag,parent_tag,act,p.respects]

theorem parent_eq (i : Fin a) (j : Fin m) (y : Fin (a * n)) :
    (layer φ p).parent y = tag i j ↔ column y = i ∧ p.parent (point y) = j :=
  finProdFinEquiv.injective.eq_iff.trans Prod.ext_iff

def active (a : ℕ) (A : Finset (Fin n)) :=
  Finset.univ.filter fun y : Fin (a * n) => point y ∈ A

theorem mem_active (A : Finset (Fin n)) (y : Fin (a * n)) :
    y ∈ active a A ↔ point y ∈ A := by
  rw [active,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]

theorem active_count (A : Finset (Fin n)) (i : Fin a) (j : Fin m) :
    ((active a A).filter (fun x => (layer φ p).parent x = tag i j)).card ≤
      (A.filter (fun x => p.parent x = j)).card := by
  apply Finset.card_le_card_of_injOn point
  · intro y hy
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨(mem_active _ _).mp ha,((parent_eq _ _ _ _ _).mp hb).2⟩
  · intro x hx y hy he
    have hx' := ((parent_eq _ _ _ _ _).mp (Finset.mem_filter.mp hx).2).1
    have hy' := ((parent_eq _ _ _ _ _).mp (Finset.mem_filter.mp hy).2).1
    exact (tag_point x).symm.trans ((congrArg₂ tag (hx'.trans hy'.symm) he).trans (tag_point y))

theorem size (i : Fin a) (j : Fin m) :
    ((layer φ p).children (tag i j)).points.length ≤ (p.children j).points.length := by
  rw [Layer.fiber_length,Layer.fiber_length]
  have he := active_count φ p Finset.univ i j
  simpa only [active,Finset.mem_univ,Finset.filter_true] using he

def project (i : Fin a) (j : Fin m) (g : (copies φ σ).stabilizer (tag i j)) :
    σ.stabilizer j := ⟨φ i g.val,by
      apply (tag_injective i)
      rw [← act]
      exact g.property⟩

theorem local_order (i : Fin a) (j : Fin m) :
    Nat.card ((layer φ p).children (tag i j)).action.toPerm.range ≤
      Nat.card (p.children j).action.toPerm.range := by
  apply (layer φ p).order_by (tag i j)
    ((p.children j).action.toPerm.rangeRestrict ∘ project φ i j)
  intro g h he x hx
  obtain ⟨l,y,rfl⟩ := exists_tag x
  rw [parent_eq,column_tag,point_tag] at hx
  obtain ⟨rfl,hj⟩ := hx
  rw [act,act]
  exact congrArg (tag _) ((p.same_local _ _ _).mp (congrArg Subtype.val he) y hj)

end GI.Tables.Label.Columns
