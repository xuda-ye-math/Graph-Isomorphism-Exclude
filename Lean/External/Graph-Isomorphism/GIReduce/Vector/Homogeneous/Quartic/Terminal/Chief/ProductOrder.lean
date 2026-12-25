module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.NativeData

@[expose] public section

/-!
# Product order on the line labels

An active position carries one label. On the other positions use the
list of spectral projectors in each slot. Cartesian enumeration needs
no arbitrary enumeration of a dependent function type.
-/

noncomputable section

namespace GI.Vector.Coordinates.Join.Quartic

open GI.FiniteAlgebra Module GI.Vector.Affine.Frame Decompose.Effective

variable {F G U X J : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {ρ : LinearRight F G U} {π : G →* Equiv.Perm X}
    (S : Decompose.System ρ (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [Module.Finite F U] [Nontrivial U] [∀ i, Module.Finite F (V i)]
    {n : J → ℕ} (e : ∀ j, Fin (n j) ≃ (L j).I)

def lineProduct : (∀ j, Fin (n j)) ≃ Label S L where
  toFun a
    | .inl _ => ()
    | .inr j => e j (a j)
  invFun b j := (e j).symm (b (.inr j))
  left_inv a := funext fun j => (e j).symm_apply_apply _
  right_inv b := by
    funext i
    cases i with
    | inl x => exact Subsingleton.elim (α := Unit) _ _
    | inr j => exact (e j).apply_symm_apply _

variable [∀ j, NeZero (n j)] (t : List J) (ht : Listing t)

def columnEquiv : Fin (indices n t).length ≃ (∀ j, Fin (n j)) :=
  Equiv.ofBijective (indices n t).get
    ⟨fun _ _ h => (indices_listing n ht).nodup.get_inj_iff.mp h,
     fun f => List.mem_iff_get.mp ((indices_listing n ht).full f)⟩

def labelOrder : Fin (indices n t).length ≃ (scheme S L).family.I :=
  (columnEquiv t ht).trans (lineProduct S L e)

def rowOrder : Fin (indices n t).length ≃ Fin (Fintype.card (scheme S L).family.I) :=
  (labelOrder S L e t ht).trans (scheme S L).family.numbering.symm

theorem actual_label (r : Fin (indices n t).length) :
    (scheme S L).family.numbering (rowOrder S L e t ht r) = labelOrder S L e t ht r :=
  (scheme S L).family.numbering.apply_symm_apply _

theorem read_line (r : Fin (indices n t).length) (j : J) :
    labelOrder S L e t ht r (.inr j) = e j ((indices n t).get r j) := rfl

theorem read_action (r : Fin (indices n t).length) (j : J) (g : G) :
    (scheme S L).family.labels.act (labelOrder S L e t ht r) g (.inr j) =
      (L j).labels.act (e j ((indices n t).get r j)) g := rfl

include e ht in
theorem length_eq :
    (indices n t).length = Fintype.card (scheme S L).family.I := by
  simpa only [Fintype.card_fin] using Fintype.card_congr (labelOrder S L e t ht)

end GI.Vector.Coordinates.Join.Quartic
