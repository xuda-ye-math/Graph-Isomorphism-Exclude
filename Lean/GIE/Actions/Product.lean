module

public import GIE.Records.Blocks
public import GIE.Candidates.Base
public import GITheory.Bound.Intersection.Wreath
public import GITheory.Group.Maps

@[expose] public section

/-! # Two independent factors and their product on ordered pairs -/

noncomputable section
namespace GIE.Actions

open GI Equiv GIE.Records GI.FiniteAlgebra.Transport

variable {G H : Type} [Group G] [Group H] {n m b t : ℕ}

def block (a : G →* Maps n) (b : H →* Maps m) : G × H →* Maps (n+m) :=
  parallel (a.comp (MonoidHom.fst G H)) (b.comp (MonoidHom.snd G H))

theorem separated (a : G →* Maps n) (b : H →* Maps m) (ha : Function.Injective a)
    (hb : Function.Injective b) : Function.Injective (block a b) := by
  intro g h e
  change combine (a g.1) (b g.2) = combine (a h.1) (b h.2) at e
  apply Prod.ext
  · apply ha
    ext j
    have x := DFunLike.congr_fun e (j.castAdd m)
    rw [left_apply,left_apply] at x
    exact congrArg (@Fin.val (n+m)) x
  · apply hb
    ext j
    have x := DFunLike.congr_fun e (Fin.natAdd n j)
    rw [right_apply,right_apply] at x
    exact Nat.add_left_cancel (congrArg Fin.val x)

def together (D : Acting G n t) (E : Acting H m t) : Acting (G × H) (n+m) t where
  embedding := block D.embedding E.embedding
  faithful := separated _ _ D.faithful E.faithful
  gens := productGenerators D.gens E.gens
  generated := by rw [listGroup_product,D.generated,E.generated,Subgroup.top_prod_top]
  small := Wreath.product_class D.small E.small
  degree := D.degree

def gridPerm (g : Maps n) (h : Maps m) : Maps (n*m) :=
  finProdFinEquiv.permCongr (g.prodCongr h)

theorem grid_apply (g : Maps n) (h : Maps m) (x : Fin n) (y : Fin m) :
    gridPerm g h (finProdFinEquiv (x,y)) = finProdFinEquiv (g x,h y) := by
  simp [gridPerm,permCongr_apply]

def cells (a : G →* Maps n) (b : H →* Maps m) : G × H →* Maps (n*m) where
  toFun u := gridPerm (a u.1) (b u.2)
  map_one' := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [grid_apply]
  map_mul' u v := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨x,y⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [grid_apply]

def attached (ρ : G →* Maps b) (a : G →* Maps n) (c : H →* Maps m) :
    G × H →* Maps (b+n*m) :=
  parallel (ρ.comp (MonoidHom.fst G H)) (cells a c)

end GIE.Actions
