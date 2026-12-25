module

public import GIReduce.LogSquared.Coordinates.AtomGate

@[expose] public section

/-! # Test a cell permutation on the original letters by fixing the exterior -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Source Equiv

namespace Observation
variable {X : Type} [DecidableEq X] [Fintype X] (B : Fin 4 → Finset X)
    (J : Subgroup (Perm X)) (u : Atoms.stabilizer B J) (c : Atoms.Color)

def mask : Perm X := Perm.ofSubtype (Atoms.coordinate B J c u)

omit [Fintype X] in
theorem apply_mask (x : X) :
    mask B J u c x = if Atoms.pattern B x = c.val then u.val x else x := by
  unfold mask
  split
  · rename_i h
    rw [Perm.ofSubtype_apply_of_mem (p := fun z => Atoms.pattern B z = c.val)
      (Atoms.coordinate B J c u) h]
    rfl
  · exact Perm.ofSubtype_apply_of_not_mem _ ‹_›

theorem size : (∑ x, if Atoms.pattern B x = c.val then 1 else 0) =
    Fintype.card (Atoms.Atom B c) := by
  rw [Fintype.card_subtype (fun x => Atoms.pattern B x = c.val),Finset.card_filter]

def passes :=
  (5 ≤ Fintype.card (Atoms.Atom B c) → (mask B J u c).sign = 1) ∧
  (¬5 ≤ Fintype.card (Atoms.Atom B c) → mask B J u c = 1)

theorem passes_iff :
    passes B J u c ↔
      (5 ≤ Fintype.card (Atoms.Atom B c) → (Atoms.coordinate B J c u).sign = 1) ∧
      (¬5 ≤ Fintype.card (Atoms.Atom B c) → Atoms.coordinate B J c u = 1) := by
  have h : mask B J u c = 1 ↔ Atoms.coordinate B J c u = 1 :=
    ⟨fun e => Perm.ofSubtype_injective (e.trans (map_one _).symm),
      fun e => by rw [mask,e,map_one]⟩
  rw [passes,h,mask,Perm.sign_ofSubtype]

theorem signal_iff : signalOk B J u ↔ u.val.sign = 1 ∧ ∀ d, passes B J u d := by
  rw [signalOk,Atoms.mem_retained]
  simp only [passes_iff,forall_and]
  rfl

end Observation

end GI.LogSquared.Coordinates.Native
end
