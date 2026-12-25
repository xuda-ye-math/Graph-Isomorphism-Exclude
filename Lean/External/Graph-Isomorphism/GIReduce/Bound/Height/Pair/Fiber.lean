module

public import GIReduce.Bound.Height.Quotient.Frame
public import GIReduce.Bound.Ordinary.Quotient

@[expose] public section

/-!
# The two-copy group over a common top

A pair belongs to the fiber product precisely when the quotient
by the frame kernel sends both entries to the same element. A
diagonal list and an independent kernel list generate the group.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Service

variable {d : ℕ} {j : Internal d} (F : Frame j)

def Fiber := equalPairs (QuotientGroup.mk' F.kernel) (QuotientGroup.mk' F.kernel)

theorem fiber_iff (p : j.cover.group × j.cover.group) :
    p ∈ F.Fiber ↔ p.1 * p.2⁻¹ ∈ F.kernel := by
  rw [Fiber,mem_equalPairs,← mul_inv_eq_one,← map_inv,← map_mul]
  exact QuotientGroup.eq_one_iff _

def fiberLeft : F.Fiber →* j.cover.group :=
  (MonoidHom.fst _ _).comp F.Fiber.subtype

def fiberRight : F.Fiber →* j.cover.group :=
  (MonoidHom.snd _ _).comp F.Fiber.subtype

theorem fiber_mem (p : F.Fiber) : F.fiberLeft p * (F.fiberRight p)⁻¹ ∈ F.kernel :=
  (F.fiber_iff p.val).mp p.property

def diagonal : j.cover.group →* F.Fiber :=
  ((MonoidHom.id _).prod (MonoidHom.id _)).codRestrict F.Fiber (by intro x; exact rfl)

def fiberList : List (j.cover.group × j.cover.group) :=
  j.cover.generators.map (fun g => (g,g)) ++ productGenerators [] F.generators

theorem fiberList_eq : listGroup F.fiberList = F.Fiber := by
  rw [fiberList,listGroup_append,listGroup_product,F.generated,Fiber,
    show listGroup ([] : List j.cover.group) = ⊥ by simp [listGroup]]
  have he : (QuotientGroup.mk' F.kernel).ker = F.kernel := QuotientGroup.ker_mk' _
  conv_lhs => rhs; rhs; rw [← he]
  apply equalPairs_generated _ _ _ _ bot_le
  · intro p hp
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hp
    rfl
  rw [List.map_map]
  change listGroup (j.cover.generators.map id) = ⊤
  rw [List.map_id,j.cover.generated]

def fiberGenerators := fullList _ _ F.fiberList_eq

theorem fiber_generated : listGroup F.fiberGenerators = ⊤ := fullList_eq _ _ _

theorem fiber_length : F.fiberGenerators.length = j.cover.generators.length + F.generators.length := by
  simp [fiberGenerators,fullList,liftList_length,fiberList,productGenerators]

def fiberAction : F.Fiber →* Perm (j.degree+j.degree) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    ((Equiv.Perm.sumCongrHom _ _).comp
      ((j.cover.group.subtype.prodMap j.cover.group.subtype).comp F.Fiber.subtype))

theorem fiber_faithful : Function.Injective F.fiberAction :=
  finSumFinEquiv.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    ((j.cover.group.subtype_injective.prodMap j.cover.group.subtype_injective).comp
      F.Fiber.subtype_injective))

def numberedFiber : Numbered (j.degree+j.degree) (j.degree+j.degree) F.Fiber where
  action := F.fiberAction
  injective := F.fiber_faithful
  gens := F.fiberGenerators
  generated := F.fiber_generated
  classBound := GammaHat.of_injective _ F.fiber_faithful (GammaHat.perm (by simp))

end GI.Faithful.Ordinary.Frame
