module

public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Order
public import GIReduce.Abelian.Types.Ownership
public import GITheory.Abelian.Types.RowsGenerators
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# A synchronized action on the top and one local domain per row

The local action need not be faithful. Triviality in a local slot
is required to imply only triviality of the corresponding denotation.
-/

noncomputable section

namespace GI.Abelian.Types.Projection.Rows

open GI.Abelian.Preliminary GI.Faithful

variable {G I : Type} [Group G] {H : Subgroup G} {m w : ℕ}
    {Q : Subgroup (Equiv.Perm (Fin m))} {p : Projection H Q}
    (S : p.Rows I) [Fintype I] [AttachmentOrder I] (T : G →* Equiv.Perm (Fin w))

def rowNumbering (I : Type) [Fintype I] [AttachmentOrder I] (m w : ℕ) :
    (Fin m ⊕ Σ _ : I, Fin w) ≃ Fin (m + Fintype.card I * w) :=
  let localIndex :=
    (Equiv.sigmaEquivProd I (Fin w)).trans
      (((AttachmentOrder.number (I := I)).prodCongr (Equiv.refl _)).trans finProdFinEquiv)
  ((Equiv.refl _).sumCongr localIndex).trans finSumFinEquiv

def localDisplay : RightAction S.group (Σ _ : I, Fin w) where
  act x z := ⟨S.action.act x.1 (S.outer z),(RightAction.ofPerm T).act x.2 (S.atRow z x.1)⟩
  act_one x := by rw [map_one,RightAction.act_one,S.atRow_one,RightAction.act_one]
  act_mul x z u := by rw [map_mul,RightAction.act_mul,S.atRow_mul,RightAction.act_mul]

def display :=
  (RightAction.ofPerm (Q.subtype.comp S.outer)).sum (S.localDisplay T)

def numberRows : S.group →* Equiv.Perm (Fin (m + Fintype.card I * w)) :=
  (rowNumbering I m w).permCongrHom.toMonoidHom.comp (S.display T).toPerm

abbrev rowOwner := Ownership.owner (D := fun _ : I => Fin w) (rowNumbering I m w)

theorem numberRows_apply (z : S.group) (x : Fin m ⊕ Σ _ : I, Fin w) :
    S.numberRows T z (rowNumbering I m w x) =
      rowNumbering I m w ((S.display T).act x z⁻¹) :=
  congrArg (rowNumbering I m w ∘ (S.display T).toPerm z)
    ((rowNumbering I m w).symm_apply_apply x)

theorem numberRows_top (z : S.group) (x : Fin m) :
    S.numberRows T z (rowNumbering I m w (.inl x)) =
      rowNumbering I m w (.inl ((S.outer z).val x)) := by
  rw [S.numberRows_apply,display,RightAction.sum_inl,RightAction.ofPerm_act,map_inv,inv_inv]
  rfl

theorem numberRows_owner (z : S.group) (y : Fin (m + Fintype.card I * w)) :
    rowOwner (I := I) (m := m) (w := w) (S.numberRows T z y) =
      withEmpty (S.action.toPerm (S.outer z)) (rowOwner (I := I) (m := m) (w := w) y) := by
  obtain ⟨x,rfl⟩ := (rowNumbering I m w).surjective y
  cases x with
  | inl x =>
    rw [S.numberRows_top,rowOwner,Ownership.owner_left,Ownership.owner_left,withEmpty_none]
  | inr x =>
    rw [S.numberRows_apply,display,RightAction.sum_inr,rowOwner]
    change Ownership.owner _ (rowNumbering I m w (.inr ⟨S.action.act x.1 (S.outer z⁻¹),_⟩)) = _
    rw [Ownership.owner_right,Ownership.owner_right,withEmpty_some,map_inv]
    rfl

theorem numberRows_kernel : (S.numberRows T).ker ≤ S.outer.ker := by
  intro z hz
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have h := S.numberRows_top T z x
  rw [MonoidHom.mem_ker.mp hz,Equiv.Perm.one_apply] at h
  exact (Sum.inl.inj ((rowNumbering I m w).injective h)).symm

theorem numberRows_fixed (z : S.group) (i : I)
    (h : ∀ y, rowOwner (I := I) (m := m) (w := w) y = some i → S.numberRows T z y = y) :
    T (S.atRow z i) = 1 := by
  apply inv_injective
  rw [inv_one]
  apply Equiv.ext
  intro x
  let y := rowNumbering I m w (.inr ⟨i,x⟩)
  have he : (S.numberRows T z)⁻¹ y = y := (S.numberRows T z).symm_apply_eq.mpr
    (h y (Ownership.owner_right (rowNumbering I m w) i x)).symm
  rw [← map_inv] at he
  unfold y at he
  rw [S.numberRows_apply,inv_inv,display,RightAction.sum_inr] at he
  exact congrArg (fun b : Σ _ : I, Fin w => b.2)
    (Sum.inr.inj ((rowNumbering I m w).injective he))

namespace Factors

variable {S} [H.Normal] {K : I → Type} [∀ i, Group (K i)] (D : S.Factors K)

def Supported := ∀ i (x : H), T x.val = 1 → x ∈ (D.project i).ker

theorem numberRows_denote (h : D.Supported T) :
    (S.numberRows T).ker ≤ D.denote.ker := by
  intro z hz
  obtain ⟨f,rfl⟩ := S.separately_range.ge (S.numberRows_kernel T hz)
  rw [D.denote_kernel,D.invisible]
  intro i
  exact h i (f i) (S.numberRows_fixed T (S.separately f) i fun y _ =>
    by rw [MonoidHom.mem_ker.mp hz,Equiv.Perm.one_apply])

end Factors

end GI.Abelian.Types.Projection.Rows

