module

public import GIReduce.LogSquared.Coordinates.BeforeSource
public import GITheory.LogSquared.Models.CharacteristicDivisor

@[expose] public section

/-!
# All positions are light for a coprime action image

Neither the cover nor the kernel has to have order prime to p.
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

open GI.Simple
variable [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Vector.Source

omit [Nontrivial N.V] [DecidableEq P] in
theorem slot_dvd :
    Nat.card (C.movingType i) ∣ Nat.card N.action.left.range := by
  obtain ⟨K,f,hf⟩ := C.relative_slot_section i
  exact (Subgroup.card_dvd_of_surjective hf).trans K.card_subgroup_dvd_card

variable (hp : ¬ p ∣ Nat.card N.action.left.range)

omit [Nontrivial N.V] [DecidableEq P] in
include hp c main in
theorem exclude_model {a} (h : outcome C i = some a) (he : a.1.val.p = p) : False := by
  let _ := C.factorEq i
  have hv := outcome_some C i c main h
  have hd := Ready.prime_dvd (a := a) (hu := (table C i).all) hv
  exact hp ((dvd_of_eq he.symm).trans (hd.trans (slot_dvd C i)))

include hp in
theorem trivial_retained (h : keptAt C i c main O) :
    weightAt C i O = 1 ∧ restriction C i O = ⊥ := by
  unfold weightAt restriction
  rcases classify C i c main O h.1 h.2 with ⟨he,_⟩|⟨a,ha,he,_⟩
  · rw [he]
    exact ⟨rfl,rfl⟩
  exact (exclude_model C _ c main hp ha he).elim

include hp in
theorem Row.all_light (R : Row C) (x : R.Positions c main O) :
    R.weight c main O x < Cutoff.threshold N.action.weight := by
  by_contra! h
  obtain ⟨i,rfl⟩ := R.heavy c main O h
  have hk := (kept_stable C i.val c main O (O.transport i.val)).mpr i.property
  rw [O.kind_target] at hk
  have he := (trivial_retained C _ c main O hp hk).1
  change Cutoff.threshold N.action.weight ≤ weightAt C (O.embed (O.kind i.val)) O at h
  exact (not_lt.mpr (h.trans he.le)) (one_light _)

end Native
end

end GI.LogSquared.Coordinates
