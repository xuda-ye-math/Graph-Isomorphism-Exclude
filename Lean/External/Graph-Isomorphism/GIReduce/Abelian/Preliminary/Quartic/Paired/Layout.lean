module

public import GIReduce.Abelian.Preliminary.Quartic.Paired.Chart

@[expose] public section

/-!
# Transport of ownership along both numbered blocks
-/

noncomputable section

namespace GI.Abelian.Preliminary.Paired

open GI.Faithful GI.Faithful.Linked.Presented.Side Centers Subgroup

variable {n t : ℕ} {H : Subgroup (Perm n)} {G : Type} [Group G]
    (q : H →* G) (Z : Subgroup G) [Z.Normal]
    {Q : Subgroup (Perm t)} {I : Type} (C : Cover.Chart H Q I n)
    (W : List H) (hw : listGroup W = Z.comap q)

theorem act_left (x : carrier q Z) (p : Fin n) :
    x.val (finSumFinEquiv (Sum.inl p)) =
      finSumFinEquiv (Sum.inl ((fst q Z x).val p)) := by
  rw [← numbered q Z x]
  exact congrArg (finSumFinEquiv ∘ Equiv.Perm.sumCongr (fst q Z x).val (snd q Z x).val)
    (finSumFinEquiv.symm_apply_apply (Sum.inl p))

theorem act_right (x : carrier q Z) (p : Fin n) :
    x.val (finSumFinEquiv (Sum.inr p)) =
      finSumFinEquiv (Sum.inr ((snd q Z x).val p)) := by
  rw [← numbered q Z x]
  exact congrArg (finSumFinEquiv ∘ Equiv.Perm.sumCongr (fst q Z x).val (snd q Z x).val)
    (finSumFinEquiv.symm_apply_apply (Sum.inr p))

variable (L : C.Layout) (h0 : C.view.ρ.toPerm = H.subtype)
    (htop : ∀ x ∈ pairs q Z, C.top x.1 = C.top x.2)

def owner (y : Fin (n+n)) := Sum.elim L.owner L.owner (finSumFinEquiv.symm y)

theorem owner_left (p : Fin n) :
    owner C L (finSumFinEquiv (Sum.inl p)) = L.owner p := by
  rw [owner,Equiv.symm_apply_apply]
  rfl

theorem owner_right (p : Fin n) :
    owner C L (finSumFinEquiv (Sum.inr p)) = L.owner p := by
  rw [owner,Equiv.symm_apply_apply]
  rfl

include htop in
theorem slots_eq (x : carrier q Z) : L.slots (fst q Z x) = L.slots (snd q Z x) :=
  (quotient_agree _ _ _).mpr (L.trivial ((quotient_agree _ _ _).mp
    (htop _ (read_mem q Z x))))

def layout : (chart q Z C W hw).Layout where
  owner := owner C L
  slots := L.slots.comp (fst q Z)
  equivariant g y := by
    rw [chart_action,MonoidHom.comp_apply]
    change owner C L (g.val y) = _
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective y
    cases p with
    | inl p =>
      rw [act_left,owner_left,owner_left]
      have h := L.equivariant (fst q Z g) p
      rw [h0] at h
      exact h
    | inr p =>
      rw [act_right,owner_right,owner_right,slots_eq q Z C L htop]
      have h := L.equivariant (snd q Z g) p
      rw [h0] at h
      exact h
  trivial := fun _ h => L.trivial h
  fixed := fun _ => L.fixed _

theorem width {w : ℕ} (h : L.Bounded w t) :
    (layout q Z C W hw L h0 htop).Bounded (2 * max w t) t := by
  intro i
  let A := {x : Fin n // L.owner x = i}
  let f : A ⊕ A → {y : Fin (n+n) // owner C L y = i}
    | .inl x => ⟨finSumFinEquiv (Sum.inl x.val),(owner_left C L x.val).trans x.property⟩
    | .inr x => ⟨finSumFinEquiv (Sum.inr x.val),(owner_right C L x.val).trans x.property⟩
  have hf : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective y
    cases a with
    | inl x => exact ⟨.inl ⟨x,(owner_left C L x).symm.trans hy⟩,rfl⟩
    | inr x => exact ⟨.inr ⟨x,(owner_right C L x).symm.trans hy⟩,rfl⟩
  have hc : Nat.card (A ⊕ A) = Nat.card A + Nat.card A := Nat.card_sum
  exact (Nat.card_le_card_of_surjective f hf).trans (hc.le.trans
    ((Nat.add_le_add (h i) (h i)).trans ((two_mul (max w t)).symm.le.trans (le_max_left _ _))))

end GI.Abelian.Preliminary.Paired
