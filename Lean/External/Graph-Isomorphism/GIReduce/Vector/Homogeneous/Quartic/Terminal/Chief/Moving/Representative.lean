module

public import GITheory.FPT.Classification
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Kernel
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Raw

@[expose] public section

/-!
# Lifting the displayed local group to the original stabilizer

The lift is the very word chosen by the normalized quotient action.
Its values need only fix the chosen slot. The lift need not be a
homomorphism and its image need not fix any line label.
-/

noncomputable section

namespace GI.Vector.Coordinates.WordImage

variable {G H : Type} [Group G] [Group H] [Finite G] (f : G →* H)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ f.ker) (s : List G) (cap : ℕ)

theorem lift_mem (hs : listGroup s = ⊤) (hi : Nat.card f.range ≤ cap) (x : G ⧸ f.ker) :
    lift f test ok s cap x ∈ representatives f test ok s cap := by
  let := dec f test ok
  obtain ⟨r,hr,he⟩ := List.mem_map.mp (full f test ok s cap hs hi x)
  unfold lift
  cases h : (representatives f test ok s cap).find? (fun g =>
      decide (QuotientGroup.mk' f.ker g = x)) with
  | none => exact (List.find?_eq_none.mp h r hr (decide_eq_true he)).elim
  | some a => exact List.mem_of_find?_eq_some h

end GI.Vector.Coordinates.WordImage

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

open GI.Bound.CurrentTop

variable [Nontrivial N.V] (main : GI.CFSG.Factors) (a : C.activeSlots)

abbrev activeGenerators : List (SlotOrbit.Fix C.activePerm a) :=
  (Join.moving (π := C.activePerm) (C.refined N.powerBase.K)).slotGens a N.gens N.generated

omit [DecidableEq P] in
theorem activeGenerators_top : listGroup (C.activeGenerators a) = ⊤ :=
  (Join.moving (π := C.activePerm) (C.refined N.powerBase.K)).slotGens_top a N.gens N.generated

abbrev activeTest :=
  letI := C.fieldEquality
  ProjectiveImage.test (C.activeMotion a) ((C.basedData C.activeRows C.activeRows_spec).linear a)

theorem activeTest_spec (g : SlotOrbit.Fix C.activePerm a) :
    C.activeTest a g = true ↔ g ∈ (ProjectiveImage.image (C.activeMotion a)).ker :=
  letI := C.fieldEquality
  ProjectiveImage.test_eq (C.activeMotion a) ((C.basedData C.activeRows C.activeRows_spec).linear a) g

abbrev activeRepresentatives :=
  WordImage.representatives (ProjectiveImage.image (C.activeMotion a))
    (C.activeTest a) (C.activeTest_spec a) (C.activeGenerators a) (2 ^ (20282 * eta d))

theorem activeRoster :
    (C.localFactor main a).roster = (C.activeRepresentatives a).map (C.localFactor main a).read := rfl

theorem activeRead_ker (g : SlotOrbit.Fix C.activePerm a) :
    (C.localFactor main a).read g = 1 ↔ g ∈ (ProjectiveImage.image (C.activeMotion a)).ker :=
  QuotientGroup.eq_one_iff _

variable (m : (C.localFactor main a).H)

def activeRepresentative : SlotOrbit.Fix C.activePerm a :=
  WordImage.lift (ProjectiveImage.image (C.activeMotion a)) (C.activeTest a)
    (C.activeTest_spec a) (C.activeGenerators a) (2 ^ (20282 * eta d)) m

theorem activeRepresentative_read :
    (C.localFactor main a).read (C.activeRepresentative main a m) = m :=
  WordImage.lift_right _ (C.activeTest a) (C.activeTest_spec a) (C.activeGenerators a) _
    (C.activeGenerators_top a) (C.relative_order N.powerBase.K main a) m

theorem activeRepresentative_mem : C.activeRepresentative main a m ∈ C.activeRepresentatives a :=
  WordImage.lift_mem _ (C.activeTest a) (C.activeTest_spec a) (C.activeGenerators a) _
    (C.activeGenerators_top a) (C.relative_order N.powerBase.K main a) m

end GI.Vector.Affine.Frame.Chief

