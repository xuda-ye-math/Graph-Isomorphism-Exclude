module

public import GIReduce.Bound.Ordinary.Nonprincipal.Ordinary.Layout
public import GIReduce.Abelian.Preliminary.Cover.Normalized

@[expose] public section

/-!
# The ordinary denominator is a product of row subgroups

One construction covers the small branch and the residual branch.
The relation list is computed before any callback. The product
witness is needed only to prove that row projections suffice.
-/

namespace GI.Abelian.Preliminary.Cover.Chart

open GI.Service GI.Faithful Subgroup

variable {H : Type} {Q I : Type*} [Group H] [Group Q] {n : ℕ}

variable {C : Chart H Q I n} {G : Type} [Group G]
    {K : I → Type} [∀ i, Group (K i)] {q : H →* G} {π : G →* Q}
    {e : π.ker ≃* (∀ i, K i)} {N : List H}

structure Cut (C : Chart H Q I n) (q : H →* G) (π : G →* Q)
    (e : π.ker ≃* (∀ i, K i)) (N : List H) : Prop extends C.Valid q π e where
  normal : ((listGroup N).map q).Normal
  full : listGroup N = ((listGroup N).map q).comap q
  rows : ∃ E : ∀ i, Subgroup (K i), (listGroup N).map q = product π e E

theorem zero_product :
    product π e (fun i => (⊥ : Subgroup (K i))) = ⊥ := by
  refine bot_unique (fun g hg => ?_)
  obtain ⟨x,rfl,hx⟩ := (product_mem π e _).mp hg
  have he : e x = 1 := funext fun i => Subgroup.mem_bot.mp (hx i)
  rw [← map_one e] at he
  rw [e.injective he,Subgroup.coe_one]
  exact one_mem _

namespace Valid

variable (h : C.Valid q π e)
include h

theorem product_cut {E : ∀ i, Subgroup (K i)} (hE : (product π e E).Normal)
    (he : listGroup N = (product π e E).comap q) : C.Cut q π e N := by
  have eq : (listGroup N).map q = product π e E := by
    rw [he,map_comap_eq_self_of_surjective h.onto]
  exact ⟨h,eq.symm ▸ hE,by rw [eq,he],⟨E,eq⟩⟩

theorem plain_cut : C.Cut q π e C.invisible := by
  apply h.product_cut (E := fun i => (⊥ : Subgroup (K i)))
  · rw [zero_product]
    infer_instance
  rw [zero_product,MonoidHom.comap_bot,h.denominator]

end Valid

variable [DecidableEq H] [DecidableEq I]

def relations (C : Chart H Q I n) :=
  if C.selected then C.residual else C.invisible

theorem Valid.cut [Finite I] [∀ i, Finite (K i)]
    (h : C.Valid q π e) (m : Moves π e) (u : ∀ i j, Nonempty (K i ≃* K j)) :
    C.Cut q π e C.relations := by
  rw [relations]
  split
  next hs =>
    obtain ⟨E,_,ha⟩ := h.accepted hs u
    exact h.product_cut (m.accepted ha) (h.residual_eq ha)
  exact h.plain_cut

end GI.Abelian.Preliminary.Cover.Chart
