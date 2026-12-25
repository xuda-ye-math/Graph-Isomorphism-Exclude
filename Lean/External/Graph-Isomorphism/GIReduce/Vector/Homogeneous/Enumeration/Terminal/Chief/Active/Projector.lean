module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Lifts

@[expose] public section

/-!
# Recovering the projector of one active slot

Each retained subset specifies an alternating quotient. We solve for
its projector in the represented prime-field matrix algebra. When no
letters are needed the same construction uses the entire slot algebra,
so it recovers the identity.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra Equiv Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors) (i : C.activeSlots)

variable [Nontrivial N.V]

def complementKernel (hi : C.needsLetters i) (B : Finset (C.lettersOf i main hi)) :=
  Partial.equalizer N.coords.endomorphisms (C.activeAlgebra i) (C.complementList main i hi B)

theorem complementKernel_spec (hi : C.needsLetters i) (B : Finset (C.lettersOf i main hi))
    (hb : B.card = Nat.card (C.lettersOf i main hi) ∨ B.card + 5 ≤ Nat.card (C.lettersOf i main hi)) :
    Partial.Represents (C.readActive i) (Alternating.kernel (C.alternatingSlot main i hi).ρ B)
      (C.complementKernel main i hi B) (ZMod p) := by
  have := GI.Vector.Coordinates.Alternating.perfect B hb
  exact Partial.represents_equalizer (H := alternatingGroup (C.lettersOf i main hi))
    (C.readActive i) (C.readActive_injective i)
    (C.readActive_mul i) _ (Alternating.unused B) _ N.coords.endomorphisms _ (C.activeRows_span i)
    (C.complement_cover main i hi B)

variable (l : ((C.simpleSlots main).pieces i).I)

def activeSpace : List (End (ZMod p) N.V) :=
  if hi : C.needsLetters i then
    C.complementKernel main i hi (((C.simpleSlots main).optional i).read hi l).val
  else C.activeAlgebra i

theorem activeSpace_spec :
    Partial.Represents (C.readActive i) (((C.simpleSlots main).pieces i).q l).ker
      (C.activeSpace main i l) (ZMod p) := by
  unfold activeSpace
  by_cases hi : C.needsLetters i
  · rw [dite_eq_left hi]
    let S := C.alternatingSlot main i hi
    let B : S.Label := ((C.simpleSlots main).optional i).read hi l
    have he : (((C.simpleSlots main).pieces i).q l).ker = Alternating.kernel S.ρ B.val := by
      ext v
      exact (((C.simpleSlots main).optional i).yes hi l v).trans (S.q_zero B v)
    rw [he]
    have hb : B.val.card = Nat.card S.Ω ∨ B.val.card + 5 ≤ Nat.card S.Ω := by
      rw [S.card B]
      exact S.chosen.1
    exact C.complementKernel_spec main i hi B.val hb
  rw [dite_eq_right hi]
  intro X
  rw [C.activeRows_span]
  constructor
  · rintro ⟨T,rfl⟩
    refine ⟨T,rfl,fun v hv => ?_⟩
    have e := (((C.simpleSlots main).optional i).no hi l v).mp hv
    rw [e,map_zero]
  exact fun ⟨T,hT,_⟩ => ⟨T,hT⟩

theorem activeIdem_exists :
    ∃ E : End N.powerBase.K (C.movingSpace i),
      C.readActive i E = Partial.projector N.coords.endomorphisms (C.activeSpace main i l) ∧
      (∀ v, ((C.simpleSlots main).pieces i).q l (E v) = ((C.simpleSlots main).pieces i).q l v) ∧
      (∀ v, ((C.simpleSlots main).pieces i).q l v = 0 → E v = 0) :=
  Partial.local_projector _ (C.readActive_injective i) (C.readActive_mul i) _ _ _
    (((C.simpleSlots main).pieces i).onto l) (C.activeSpace_spec main i l)

def activeIdem : End N.powerBase.K (C.movingSpace i) := (C.activeIdem_exists main i l).choose

def activeProject : End N.powerBase.K N.V := C.refinement.algebra (.inl i) (C.activeIdem main i l)

theorem activeProject_eq :
    C.activeProject main i l = C.refinement.algebra (.inl i) (C.activeIdem main i l) := rfl

theorem activeIdem_q (v : C.movingSpace i) :
    ((C.simpleSlots main).pieces i).q l (C.activeIdem main i l v) =
      ((C.simpleSlots main).pieces i).q l v :=
  (C.activeIdem_exists main i l).choose_spec.2.1 v

theorem activeIdem_zero (v : C.movingSpace i) (hv : ((C.simpleSlots main).pieces i).q l v = 0) :
    C.activeIdem main i l v = 0 := (C.activeIdem_exists main i l).choose_spec.2.2 v hv

theorem activeProject_read :
    (C.activeProject main i l).restrictScalars (ZMod p) =
      Partial.projector N.coords.endomorphisms (C.activeSpace main i l) :=
  (C.activeIdem_exists main i l).choose_spec.1

end GI.Vector.Affine.Frame.Chief

end
