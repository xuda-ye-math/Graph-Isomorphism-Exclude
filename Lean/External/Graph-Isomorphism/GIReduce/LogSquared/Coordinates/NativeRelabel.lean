module

public import GIReduce.LogSquared.Coordinates.NativeLetters

@[expose] public section

/-!
# Consistent relabelling on all natural factors of degree at least nine
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)


open Equiv
variable [DecidableEq P]

section

variable (g : N.G) (i j : C.activeSlots) (h : C.activePerm g i = j)
    (hi : compress C i) (hj : compress C j)

def letterQuotient :
    alternatingGroup (letters C j hj) ≃* alternatingGroup (letters C i hi) :=
  ((model C j hj).symm.trans (C.movingAt g i j h).symm).trans (model C i hi)

theorem letter_exists :
    ∃ e : letters C j hj ≃ letters C i hi, e.altCongrHom = letterQuotient C g i j h hi hj := by
  have hj₇ : 7 ≤ Nat.card (letters C j hj) := seven C j hj
  have hi₇ : 7 ≤ Nat.card (letters C i hi) := seven C i hi
  exact (GI.Alternating.natural hj₇ (GI.Alternating.same_degree (by omega) (by omega)
    (letterQuotient C g i j h hi hj)) _).exists

def letterMove : letters C j hj ≃ letters C i hi :=
  (letter_exists C g i j h hi hj).choose

theorem letterMove_equiv :
    (letterMove C g i j h hi hj).altCongrHom = letterQuotient C g i j h hi hj :=
  (letter_exists C g i j h hi hj).choose_spec

theorem letterMove_apply (t : alternatingGroup (letters C j hj)) :
    (model C j hj).symm t =
      C.movingAt g i j h
        ((model C i hi).symm ((letterMove C g i j h hi hj).altCongrHom t)) := by
  rw [letterMove_equiv,letterQuotient,MulEquiv.trans_apply,MulEquiv.trans_apply,
    MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]

end

theorem letterMove_one (i : C.activeSlots) (hi : compress C i) (h : C.activePerm 1 i = i) :
    letterMove C 1 i i h hi hi = Equiv.refl _ := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (seven C i hi))
  rw [letterMove_equiv,letterQuotient,C.movingAt_one]
  apply MulEquiv.ext
  intro t
  change (model C i hi) ((model C i hi).symm t) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rfl

theorem letterMove_mul (g h : N.G) (i j k : C.activeSlots)
    (hj : C.activePerm h i = j) (hk : C.activePerm g j = k) (he : C.activePerm (g*h) i = k)
    (hi : compress C i) (h₁ : compress C j) (h₂ : compress C k) :
    letterMove C (g*h) i k he hi h₂ =
      (letterMove C g j k hk h₁ h₂).trans (letterMove C h i j hj hi h₁) := by
  apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (seven C i hi))
  apply MulEquiv.ext
  intro t
  have ht : ((letterMove C g j k hk h₁ h₂).trans (letterMove C h i j hj hi h₁)).altCongrHom t =
      (letterMove C h i j hj hi h₁).altCongrHom ((letterMove C g j k hk h₁ h₂).altCongrHom t) :=
    Subtype.ext rfl
  apply (model C i hi).symm.injective
  apply (C.movingAt (g*h) i k he).injective
  rw [ht,← letterMove_apply,C.movingAt_mul g h i j k hj hk he,
    MulEquiv.trans_apply,← letterMove_apply,← letterMove_apply]

variable [Nontrivial N.V]

def alternatingSlot (i : C.activeSlots) (hi : compress C i) :
    Alternating.Slot N.powerBase.K (C.movingSpace i) where
  Ω := letters C i hi
  large := (by decide : 6 ≤ 7).trans (seven C i hi)
  dim := inferInstance
  nontrivial := by
    have : NeZero (C.refinement.dim (.inl i)) := ⟨ne_zero_of_lt
      ((by decide : 0 < 2).trans_le (C.refinement_degree i).1)⟩
    exact inferInstanceAs (Nontrivial (Fin (C.refinement.dim (.inl i)) → N.powerBase.K))
  ρ := (C.movingAction i).comap (model C i hi).symm.toMonoidHom
  simple U hU := by
    apply C.movingSimple i U
    intro t
    obtain ⟨g,rfl⟩ := (model C i hi).symm.surjective t
    exact hU g

theorem letter_compat (g : N.G) (i : C.activeSlots) (hi : compress C i) :
    let hj := (stable C i g).mpr hi
    Alternating.Intertwines
      (alternatingSlot C (C.activePerm g i) hj).ρ (alternatingSlot C i hi).ρ
      (letterMove C g i _ rfl hi hj) (C.movingSystem.lift g i) := by
  intro hj a
  have h := C.movingFactor g i
    ((model C i hi).symm ((letterMove C g i _ rfl hi hj).altCongrHom a))
  erw [← letterMove_apply C g i _ rfl hi hj a] at h
  exact h

def simpleSlots : SimpleSlots C.movingSystem where
  positive i := by
    rw [finrank_pi,Fintype.card_fin]
    exact (by decide : 0 < 2).trans_le (C.refinement_degree i).1
  C := compress C
  stable g i := stable C i g
  slot := alternatingSlot C
  e := letterMove C
  one := letterMove_one C
  mul := letterMove_mul C
  compat := letter_compat C


theorem simple_invisible {g : N.G} (hg : g ∈ N.action.left.ker)
    (a : (simpleSlots C).Label) : (simpleSlots C).labels.act a g = a := by
  funext x j
  apply (simpleSlots C).ext x
  intro hx
  change compress C x at hx
  have hf : C.activePerm g x = x := DFunLike.congr_fun
    (MonoidHom.mem_ker.mp (C.invisible_perm hg)) x
  have eq := (simpleSlots C).move_data g x x hf hx hx (fun k => a k j)
  let u : C.slotFix x := ⟨g,(SlotOrbit.mem_fix _ _ _).mpr hf⟩
  have hu : C.movingAt g x x hf = MulEquiv.refl _ := C.movingAut_invisible x u hg
  have he : letterMove C g x x hf hx hx = Equiv.refl _ := by
    apply GI.Alternating.relabel_unique ((by decide : 4 ≤ 7).trans (seven C x hx))
    rw [letterMove_equiv C g x x hf hx hx,letterQuotient,hu]
    apply MulEquiv.ext
    intro t
    change (model C x hx) ((model C x hx).symm t) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine eq.trans ?_
  change (Finset.map (letterMove C g x x hf hx hx).toEmbedding _) = _
  rw [he]
  exact Finset.map_refl

end Native
end

end GI.LogSquared.Coordinates

