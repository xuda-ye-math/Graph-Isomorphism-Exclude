module

public import GIReduce.Bound.LogSquared.BuildChain.Scan

@[expose] public section

/-!
# A full transversal suffices to certify a chief factor
-/

set_option autoImplicit false
namespace GI.LogSquared.Wide.BuildChain

open GI.Service GI.Tables.Fixed GI.ChiefStep GI.Vector.Affine.Search
variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (B U : Node G (Fintype.card X))

variable (h : B.group < U.group) (L : Transversal B.group U.group)

include h in
theorem first :
    ChiefStep B.group (scan D s hs B L.reps U).group := by
  have ht := scan_spec D s hs B L.reps U h
  refine ⟨ht.1,fun K hK hb hu => ?_⟩
  by_cases he : K = B.group
  · exact Or.inl he
  right
  obtain ⟨a,ha,ha'⟩ := Set.exists_of_ssubset
    (show (B.group : Set G) ⊂ K from (show B.group < K from lt_of_le_of_ne hb (Ne.symm he)))
  obtain ⟨r,hr,hr'⟩ := L.covers a (ht.2.1 (hu ha))
  have hq : r / a ∈ B.group := QuotientGroup.eq_iff_div_mem.mp hr'
  have hk : r ∈ K := by simpa using K.mul_mem (hb hq) ha
  have hn : r ∉ B.group := fun hr => ha' (by
    simpa [div_eq_mul_inv] using B.group.mul_mem (B.group.inv_mem hq) hr)
  exact le_antisymm hu ((ht.2.2 r hr (hu hk) hn).trans (B.grow_le D s hs r hb hk))

structure Link {n : ℕ} (B : Node G n) where
  upper : Node G n
  chief : ChiefStep B.group upper.group

def link : Link B := ⟨_, first D s hs B U h L⟩

def Link.factor {n : ℕ} {A : Node G n} (a : Link A) :
    Factor n A.group a.upper.group :=
  ⟨A.gens,a.upper.gens,A.generated,a.upper.generated,A.short,a.upper.short,a.chief⟩

end GI.LogSquared.Wide.BuildChain
