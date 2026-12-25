module

public import GIReduce.Abelian.Preliminary.Quartic.GeneralPair.Slots

@[expose] public section

/-!
# Assigning each numbered block to its own family of slots

Forgetting the side of each row takes each slot into the corresponding
slot of the merged layout. The shared top is included in this estimate.
-/

namespace GI.Abelian.Preliminary.GeneralPair

open GI.Faithful Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    {Q : Subgroup (Perm t)} {I : Type} {K : I → Type} [∀ i, Group (K i)]
    (q : H →* G) (C : Cover.Chart H Q I n) (π : G →* Q)

def first := (MonoidHom.fst H H).comp (Paired.visible q π.ker)
def second := (MonoidHom.snd H H).comp (Paired.visible q π.ker)

variable (htop : C.top = π.comp q) (hw : listGroup C.roots = π.ker.comap q)
    (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)

include htop in
theorem same (x : Paired.carrier q π.ker) : C.top (first q π x) = C.top (second q π x) := by
  rw [htop]
  exact (denote q π x).property

def owner (y : Fin (n+n)) : Option (I ⊕ I) :=
  Sum.elim (Option.map Sum.inl ∘ L.owner) (Option.map Sum.inr ∘ L.owner)
    (finSumFinEquiv.symm y)

theorem owner_left (p : Fin n) :
    owner C L (finSumFinEquiv (Sum.inl p)) = (L.owner p).map Sum.inl := by
  rw [owner,Equiv.symm_apply_apply]
  rfl

theorem owner_right (p : Fin n) :
    owner C L (finSumFinEquiv (Sum.inr p)) = (L.owner p).map Sum.inr := by
  rw [owner,Equiv.symm_apply_apply]
  rfl

theorem act_left (x : Paired.carrier q π.ker) (p : Fin n) :
    x.val (finSumFinEquiv (Sum.inl p)) =
      finSumFinEquiv (Sum.inl ((first q π x).val p)) := by
  rw [first,Paired.visible_eq]
  exact Paired.act_left q π.ker x p

theorem act_right (x : Paired.carrier q π.ker) (p : Fin n) :
    x.val (finSumFinEquiv (Sum.inr p)) =
      finSumFinEquiv (Sum.inr ((second q π x).val p)) := by
  rw [second,Paired.visible_eq]
  exact Paired.act_right q π.ker x p

include htop in
theorem same_slots (x : Paired.carrier q π.ker) :
    L.slots (first q π x) = L.slots (second q π x) :=
  (quotient_agree _ _ _).mpr (L.trivial ((quotient_agree _ _ _).mp (same q C π htop x)))

def layout : (chart q C π hw).Layout where
  owner := owner C L
  slots := (slots C L).comp (first q π)
  equivariant g y := by
    rw [action,MonoidHom.comp_apply]
    change owner C L (g.val y) = _
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      rw [act_left,owner_left,owner_left,slots_left]
      have h := L.equivariant (first q π g) p
      rw [h0] at h
      exact congrArg (Option.map Sum.inl) h
    | inr p =>
      rw [act_right,owner_right,owner_right,slots_right,same_slots q C π htop L]
      have h := L.equivariant (second q π g) p
      rw [h0] at h
      exact congrArg (Option.map Sum.inr) h
  trivial := fun _ h => slots_trivial C L h
  fixed := fun _ => rfl

theorem forget (p : Fin (n+n)) : (owner C L p).map Double.idx = Paired.owner C L p := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective p
  cases i with
  | inl i =>
    rw [owner_left,Paired.owner_left]
    cases L.owner i <;> rfl
  | inr i =>
    rw [owner_right,Paired.owner_right]
    cases L.owner i <;> rfl

theorem width {w : ℕ} (hL : L.Bounded w t) :
    (layout q C π htop hw L h0).Bounded (2 * max w t) t := by
  intro i
  let f : {y // owner C L y = i} → {y // Paired.owner C L y = i.map Double.idx} :=
    fun y => ⟨y.val,(forget C L y.val).symm.trans (congrArg (Option.map Double.idx) y.property)⟩
  have hf : Function.Injective f := by
    intro x y he
    have h := congrArg Subtype.val he
    exact Subtype.ext h
  exact (Nat.card_le_card_of_injective f hf).trans
    (Paired.width q π.ker C C.roots hw L h0 (Paired.same_top q π.ker C π htop le_rfl)
      hL (i.map Double.idx))

end GI.Abelian.Preliminary.GeneralPair
