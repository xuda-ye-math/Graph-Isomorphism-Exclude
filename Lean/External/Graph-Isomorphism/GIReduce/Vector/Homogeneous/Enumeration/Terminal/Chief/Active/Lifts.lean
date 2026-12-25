module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Active.Represented
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Grids
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Rosters
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Lift

@[expose] public section

/-!
# Lifting the even permutations fixing the retained letters

The stabilizer representatives cover all induced automorphisms. Selecting
the even readings fixing the specified subset therefore gives a full
list for the complementary alternating group. The visible matrices
realize its native action up to invertible scalars.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.FiniteAlgebra Equiv Module

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (main : GI.CFSG.Factors) (i : C.activeSlots)

abbrev readActive (T : End N.powerBase.K (C.movingSpace i)) : End (ZMod p) N.V :=
  (C.refinement.algebra (.inl i) T).restrictScalars (ZMod p)

omit [DecidableEq P] in
theorem readActive_injective : Function.Injective (C.readActive i) :=
  fun _ _ h => C.refinement.injective _ (LinearMap.restrictScalars_injective (ZMod p) h)

omit [DecidableEq P] in
theorem readActive_mul (x y : End N.powerBase.K (C.movingSpace i)) :
    C.readActive i (x*y) = C.readActive i x * C.readActive i y := by
  unfold readActive
  rw [map_mul]
  rfl

omit [DecidableEq P] in
theorem readActive_zero : C.readActive i 0 = 0 := by
  rw [readActive,map_zero]
  rfl

theorem activeRows_span (X : End (ZMod p) N.V) :
    X ∈ rowSpan (ZMod p) (C.activeAlgebra i) ↔ ∃ T, C.readActive i T = X := by
  rw [C.activeAlgebra_iff]
  constructor
  · rintro ⟨_,⟨T,rfl⟩,rfl⟩
    exact ⟨T,rfl⟩
  rintro ⟨T,rfl⟩
  exact ⟨_,⟨T,rfl⟩,rfl⟩

variable [Nontrivial N.V] (hi : C.needsLetters i)

theorem lift_permutation (g : C.slotFix i) (x : alternatingGroup (C.lettersOf i main hi))
    (hx : C.letterPerm i main hi g = x.val) :
    ∃ a : N.powerBase.Kˣ, C.readActive i
      ((a : N.powerBase.K) • ((C.alternatingSlot main i hi).ρ.act x).toLinearMap) =
        (C.activeLift i g).restrictScalars (ZMod p) := by
  let e := C.letterModel i main hi
  obtain ⟨u,rfl⟩ := (e.surjective.comp (C.upperRead_onto i)) x
  have h : C.movingAut i g = C.movingAut i (C.upperFix i u) := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← C.letterPerm_eq_one i main hi,
      map_mul,map_inv,mul_inv_eq_one,hx,C.letterPerm_inner]
    rfl
  obtain ⟨b,hb⟩ := Normalized.proportional _ _ (C.fixedKernel i) h
  obtain ⟨c,hc⟩ := C.fixedInner i u
  have he : ((C.activeMotion i).act g).toLinearMap =
      ((b*c : N.powerBase.Kˣ) : N.powerBase.K) •
        ((C.alternatingSlot main i hi).ρ.act (e (C.upperRead i u))).toLinearMap := by
    apply LinearMap.ext
    intro v
    change (C.fixedAction i).act g v =
      ((b*c : N.powerBase.Kˣ) : N.powerBase.K) • (C.movingAction i).act (e.symm (e (C.upperRead i u))) v
    rw [hb,hc,e.symm_apply_apply,Units.val_mul,mul_smul]
  obtain ⟨a,ha⟩ := C.activeLift_spec i g
  refine ⟨a*(b*c),?_⟩
  rw [ha,he,readActive,Units.val_mul,mul_smul,map_smul]
  rfl

variable (B : Finset (C.lettersOf i main hi))

def complementWords :=
  (C.activeRepresentatives i).filter fun g =>
    decide ((C.letterPerm i main hi g).sign = 1 ∧ ∀ x ∈ B, C.letterPerm i main hi g x = x)

def complementList :=
  (C.complementWords main i hi B).map fun g => (C.activeLift i g).restrictScalars (ZMod p)

theorem complement_cover :
    Partial.Covers (C.readActive i) (C.alternatingSlot main i hi).ρ (Alternating.unused B)
      (C.complementList main i hi B) := by
  constructor
  · intro X hX
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hX
    obtain ⟨hs,hf⟩ := of_decide_eq_true (List.mem_filter.mp hg).2
    let x : alternatingGroup (C.lettersOf i main hi) :=
      ⟨C.letterPerm i main hi g,Perm.mem_alternatingGroup.mpr hs⟩
    exact ⟨x,(Alternating.mem_unused B x).mpr hf,C.lift_permutation main i hi g x rfl⟩
  intro x hx
  obtain ⟨g,hg,he⟩ := C.letterPerm_all main i hi ⟨x.val,C.letterPerm_full i main hi x.property⟩
  have hw : g ∈ C.complementWords main i hi B := by
    refine List.mem_filter.mpr ⟨hg,decide_eq_true ?_⟩
    change C.letterPerm i main hi g = x.val at he
    rw [he]
    exact ⟨Perm.mem_alternatingGroup.mp x.property,(Alternating.mem_unused B x).mp hx⟩
  exact ⟨_,List.mem_map_of_mem hw,C.lift_permutation main i hi g x he⟩

end GI.Vector.Affine.Frame.Chief

end
