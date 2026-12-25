module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rows.Digits

@[expose] public section

/-!
# Testing a joint row image

A point test compares the source at the moved slot with the target
at the given slot. The source letters travel back along the slot map.
Unrecognized slots have a unique label, so they need no point tests.
-/

noncomputable section

namespace GI.Vector.Coordinates.SimpleSlots

private theorem map_test {X Y : Type} (e : X ≃ Y) (A : Finset X) (B : Finset Y) :
    A.map e.toEmbedding = B ↔ ∀ x, x ∈ A ↔ e x ∈ B := by
  constructor
  · rintro rfl x
    rw [Finset.mem_map_equiv,e.symm_apply_apply]
  · intro h
    ext y
    rw [Finset.mem_map_equiv,h,e.apply_symm_apply]

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
    {M : TensorMotion F V G} (S : SimpleSlots M)

theorem point_test (u v : S.Label) (g : G) (a : X) :
    S.labels.act u g a = v a ↔
      ∀ ha : S.C a, ∀ j, ∀ x : (S.slot (M.π g a) (S.source g a ha)).Ω,
        x ∈ S.B u (M.π g a) (S.source g a ha) j ↔
          S.e g a _ rfl ha (S.source g a ha) x ∈ S.B v a ha j := by
  constructor
  · intro h ha j
    apply (map_test _ _ _).mp
    have he := S.move_data g a _ rfl ha (S.source g a ha) (fun i => u i j)
    have h' : S.move g a (u (M.π g a) j) = v a j := congrFun h j
    rw [h'] at he
    exact he.symm
  · intro h
    funext j
    apply S.ext a
    intro ha
    exact (S.move_data g a _ rfl ha (S.source g a ha) (fun i => u i j)).trans
      ((map_test _ _ _).mpr (h ha j))

end GI.Vector.Coordinates.SimpleSlots

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

variable (r s : Fin (C.jointRows main).length) (g : N.G)

def activeTestAt (a : C.activeSlots) : Prop :=
  ∀ ha : C.needsLetters a, ∀ j, ∀ x : C.lettersOf (C.activePerm g a) main
    ((C.needsLetters_stable a g).mpr ha),
    x ∈ (C.atRow main r).sets (C.activePerm g a) ((C.needsLetters_stable a g).mpr ha) j ↔
    C.letterMove main g a _ rfl ha ((C.needsLetters_stable a g).mpr ha) x ∈
      (C.atRow main s).sets a ha j

def lineTestAt (b : C.otherSlots) : Prop :=
  C.testLine b g ((C.jointRows main).get r (.inr b))
    ((C.jointRows main).get s (.inr b)) = true

theorem activeTest_iff (a : C.activeSlots) :
    C.activeTestAt main r s g a ↔
      (C.jointFamily main).labels.act (C.jointLabel main r) g (.inl a) =
        C.jointLabel main s (.inl a) := by
  rw [← C.atRow_label main r,← C.atRow_label main s]
  exact ((C.simpleSlots main).point_test (C.atRow main r).simpleLabel
    (C.atRow main s).simpleLabel g a).symm

theorem joint_test :
    (C.orderedChart main).labels.toPerm g r = s ↔
      (∀ a, C.activeTestAt main r s g⁻¹ a) ∧ (∀ b, C.lineTestAt main r s g⁻¹ b) := by
  rw [C.ordered_image]
  constructor
  · intro h
    refine ⟨fun a => (C.activeTest_iff main r s g⁻¹ a).mpr (congrFun h (.inl a)),fun b => ?_⟩
    apply (C.testLine_spec b _ _ _).mpr
    exact congrFun h (.inr b)
  · rintro ⟨ha,hb⟩
    funext k
    change C.activeSlots ⊕ C.otherSlots at k
    cases k with
    | inl a => exact (C.activeTest_iff main r s g⁻¹ a).mp (ha a)
    | inr b => exact (C.testLine_spec b _ _ _).mp (hb b)

end GI.Vector.Affine.Frame.Chief

end
