module

public import GITheory.Bound.Intersection.WreathGenerators
public import GITheory.Bound.Rows.Display
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Numbered disjoint copies of a nonempty faithful domain

The imprimitive action itself detects the outer permutation whenever
there is a point in each copy. Use just the disjoint copies as the
numbered domain. The outer permutation is the induced row action.
-/

namespace GI.Wreath

variable {I G H : Type} [Group G] [Group H] {m n : ℕ}
    (e : I ≃ Fin m) (ρ : G →* Equiv.Perm (Fin n))

def blockLetters (e : I ≃ Fin m) (n : ℕ) : (I × Fin n) ≃ Fin (m*n) :=
  (e.prodCongr (Equiv.refl _)).trans finProdFinEquiv

def disjoint : Wreath G I →* Equiv.Perm (Fin (m*n)) :=
  (blockLetters e n).permCongrHom.toMonoidHom.comp (action I (RightAction.ofPerm ρ)).toPerm

theorem disjoint_apply (g : Wreath G I) (i : I) (a : Fin n) :
    (disjoint e ρ g)⁻¹ (blockLetters e n (i,a)) =
      blockLetters e n (g.outer⁻¹ i,(ρ (g.base i))⁻¹ a) := by
  rw [← map_inv]
  change ((blockLetters e n).permCongr ((action I (RightAction.ofPerm ρ)).toPerm g⁻¹)) _ = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply,RightAction.toPerm_apply,inv_inv]
  rfl

theorem disjoint_injective (hn : 0 < n) (hρ : Function.Injective ρ) :
    Function.Injective (disjoint e ρ) := by
  intro g h he
  have ht (i : I) (a : Fin n) :
      (g.outer⁻¹ i,(ρ (g.base i))⁻¹ a) = (h.outer⁻¹ i,(ρ (h.base i))⁻¹ a) :=
    (blockLetters e n).injective (by rw [← disjoint_apply,← disjoint_apply,he])
  exact Wreath.ext (funext fun i => hρ (inv_inj.mp (Equiv.ext fun a =>
    congrArg Prod.snd (ht i a)))) (inv_inj.mp (Equiv.ext fun i => congrArg Prod.fst (ht i ⟨0,hn⟩)))

def disjointOwner (e : I ≃ Fin m) (n : ℕ) (t : Fin (m*n)) := e ((blockLetters e n).symm t).1

theorem disjointOwner_eq (i : I) (a : Fin n) :
    disjointOwner e n (blockLetters e n (i,a)) = e i := by
  rw [disjointOwner,Equiv.symm_apply_apply]

variable (f : H →* Wreath G I)

def rowPerm : H →* Equiv.Perm (Fin m) :=
  e.permCongrHom.toMonoidHom.comp ((projection G I).comp f)

def display (hn : 0 < n) : Faithful.Rows.Display H (rowPerm e f).ker where
  n := m*n
  k := m
  points := RightAction.ofPerm ((disjoint e ρ).comp f)
  rows := RightAction.ofPerm (rowPerm e f)
  owner := disjointOwner e n
  onto j := ⟨blockLetters e n (e.symm j,⟨0,hn⟩),by rw [disjointOwner_eq,e.apply_symm_apply]⟩
  equivariant := by
    intro t g
    obtain ⟨⟨i,a⟩,rfl⟩ := (blockLetters e n).surjective t
    rw [RightAction.ofPerm_act,MonoidHom.comp_apply,disjoint_apply,disjointOwner_eq,
      disjointOwner_eq,RightAction.ofPerm_act,← map_inv]
    change _ = (e.permCongr (f g⁻¹).outer) _
    rw [Equiv.permCongr_apply,e.symm_apply_apply,map_inv]
    rfl
  trivial := by rw [RightAction.toPerm_ofPerm]

theorem display_fiber (hn : 0 < n) (i : Fin m) :
    Nat.card ((display e ρ f hn).Fiber i) = n := by
  let u : Fin n → (display e ρ f hn).Fiber i := fun a =>
    ⟨blockLetters e n (e.symm i,a),(disjointOwner_eq e _ _).trans (e.apply_symm_apply _)⟩
  have hi : Function.Injective u :=
    fun _ _ h => congrArg Prod.snd ((blockLetters e n).injective (congrArg Subtype.val h))
  have hs : Function.Surjective u := by
    rintro ⟨t,ht⟩
    obtain ⟨⟨j,a⟩,rfl⟩ := (blockLetters e n).surjective t
    have he : e j = i := (disjointOwner_eq e j a).symm.trans ht
    refine ⟨a,Subtype.ext ?_⟩
    change blockLetters e n (e.symm i,a) = blockLetters e n (j,a)
    rw [← he,e.symm_apply_apply]
  exact (Nat.card_congr (Equiv.ofBijective u ⟨hi,hs⟩).symm).trans (Nat.card_fin _)

end GI.Wreath
