module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Order

@[expose] public section

/-!
# Transport between active simple factors of a chief series

An element of the cover induces a specified isomorphism between the
simple factors it permutes. We prove its laws using the projections
from the product of all active chief sections. The image of a fixed
slot's stabilizer contains the entire inner automorphism group.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

abbrev movingType (i : C.activeSlots) := C.activeSeries.slotType i
abbrev activeProduct := ∀ j : C.activeIndices, C.activeSeries.M j.val

def activeAction (g : N.G) (v : C.activeProduct) : C.activeProduct :=
  fun j => C.activeSeries.action j.val g (v j)

def readSlot (i : C.activeSlots) (v : C.activeProduct) : C.movingType i := v i.1 i.2

theorem readSlot_onto (i : C.activeSlots) : Function.Surjective (C.readSlot i) := by
  intro t
  refine ⟨Function.update (fun _ => 1) i.1 (fun _ => t), ?_⟩
  rw [readSlot, Function.update_self]

theorem activeAction_one (v : C.activeProduct) : C.activeAction 1 v = v := by
  funext i
  rw [activeAction, map_one, MulAut.one_apply]

theorem activeAction_mul (g h : N.G) (v : C.activeProduct) :
    C.activeAction (g*h) v = C.activeAction g (C.activeAction h v) := by
  funext i
  rw [activeAction, map_mul]
  rfl

def slotHom (g : N.G) (i j : C.activeSlots) (he : C.activePerm g i = j) :
    C.movingType i →* C.movingType j := by
  subst j
  let A := C.activeSeries.action i.1.val g
  exact (MonoidHom.mk' (fun v : C.activeSeries.M i.1.val =>
      v (GI.Simple.factorPerm A i.2)) (fun _ _ => rfl)).comp
    (A.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => C.movingType i) i.2))

theorem slotHom_read (g : N.G) (i j : C.activeSlots) (he : C.activePerm g i = j)
    (v : C.activeProduct) :
    C.slotHom g i j he (C.readSlot i v) = C.readSlot j (C.activeAction g v) := by
  subst j
  exact (GI.Simple.moves_factorPerm (C.activeSeries.action i.1.val g) i.2).coordinate_eq
    (Pi.mulSingle i.2 (v i.1 i.2)) (v i.1) (Pi.mulSingle_eq_same _ _)

theorem slotHom_one (i : C.activeSlots) (he : C.activePerm 1 i = i) (t : C.movingType i) :
    C.slotHom 1 i i he t = t := by
  obtain ⟨v,rfl⟩ := C.readSlot_onto i t
  rw [slotHom_read,activeAction_one]

theorem slotHom_mul (g h : N.G) (i j k : C.activeSlots)
    (hj : C.activePerm h i = j) (hk : C.activePerm g j = k)
    (he : C.activePerm (g*h) i = k) (t : C.movingType i) :
    C.slotHom (g*h) i k he t = C.slotHom g j k hk (C.slotHom h i j hj t) := by
  obtain ⟨v,rfl⟩ := C.readSlot_onto i t
  rw [slotHom_read,slotHom_read,slotHom_read,activeAction_mul]

def movingAt (g : N.G) (i j : C.activeSlots) (he : C.activePerm g i = j) :
    C.movingType i ≃* C.movingType j :=
  let h : C.activePerm g⁻¹ j = i := by rw [map_inv, ← he]; exact Equiv.symm_apply_apply _ _
  { toFun := C.slotHom g i j he
    invFun := C.slotHom g⁻¹ j i h
    left_inv := fun t => by
      rw [← C.slotHom_mul _ _ _ _ _ he h (by rw [inv_mul_cancel,map_one]; rfl)]
      simp only [inv_mul_cancel,slotHom_one]
    right_inv := fun t => by
      rw [← C.slotHom_mul _ _ _ _ _ h he (by rw [mul_inv_cancel,map_one]; rfl)]
      simp only [mul_inv_cancel,slotHom_one]
    map_mul' := map_mul _ }

theorem movingAt_read (g : N.G) (i j : C.activeSlots) (he : C.activePerm g i = j)
    (v : C.activeProduct) :
    C.movingAt g i j he (C.readSlot i v) = C.readSlot j (C.activeAction g v) :=
  C.slotHom_read g i j he v

theorem movingAt_one (i : C.activeSlots) (he : C.activePerm 1 i = i) :
    C.movingAt 1 i i he = MulEquiv.refl _ :=
  MulEquiv.ext (C.slotHom_one i he)

theorem movingAt_mul (g h : N.G) (i j k : C.activeSlots)
    (hj : C.activePerm h i = j) (hk : C.activePerm g j = k)
    (he : C.activePerm (g*h) i = k) :
    C.movingAt (g*h) i k he = (C.movingAt h i j hj).trans (C.movingAt g j k hk) :=
  MulEquiv.ext (C.slotHom_mul g h i j k hj hk he)

abbrev slotFix (i : C.activeSlots) := SlotOrbit.Fix C.activePerm i

theorem slot_fixed (i : C.activeSlots) (g : C.slotFix i) : C.activePerm g.val i = i :=
  (SlotOrbit.mem_fix _ _ _).mp g.property

def movingAut (i : C.activeSlots) : C.slotFix i →* MulAut (C.movingType i) where
  toFun g := C.movingAt g.val i i (C.slot_fixed i g)
  map_one' := C.movingAt_one i _
  map_mul' g h := C.movingAt_mul g.val h.val i i i _ _ _

def upperFix (i : C.activeSlots) : C.activeSeries.upper i.1.val →* C.slotFix i :=
  (C.activeSeries.upper i.1.val).subtype.codRestrict _ fun g => by
    apply (SlotOrbit.mem_fix _ _ _).mpr
    change (⟨i.1,GI.Simple.factorPerm (C.activeSeries.action i.1.val g.val) i.2⟩ : C.activeSlots) = i
    rw [C.activeSeries.action_inner,GI.Simple.factorPerm_conj]
    rfl

def upperRead (i : C.activeSlots) : C.activeSeries.upper i.1.val →* C.movingType i :=
  (MonoidHom.mk' (fun v : C.activeSeries.M i.1.val => v i.2) (fun _ _ => rfl)).comp
    (C.activeSeries.project i.1.val)

theorem upperRead_onto (i : C.activeSlots) : Function.Surjective (C.upperRead i) := by
  intro t
  obtain ⟨g,hg⟩ := C.activeSeries.onto i.1.val (fun _ => t)
  exact ⟨g,congrFun hg i.2⟩

theorem movingAut_upper (i : C.activeSlots) (g : C.activeSeries.upper i.1.val) :
    C.movingAut i (C.upperFix i g) = MulAut.conj (C.upperRead i g) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨v,rfl⟩ := C.readSlot_onto i t
  refine (C.movingAt_read _ _ _ (C.slot_fixed i (C.upperFix i g)) v).trans ?_
  change C.activeSeries.action i.1.val g.val (v i.1) i.2 = _
  rw [C.activeSeries.action_inner]
  rfl

theorem movingAut_full (i : C.activeSlots) :
    GI.Simple.inner (C.movingType i) ≤ (C.movingAut i).range := by
  rintro _ ⟨t,rfl⟩
  obtain ⟨g,rfl⟩ := C.upperRead_onto i t
  exact ⟨C.upperFix i g,C.movingAut_upper i g⟩

theorem movingAut_invisible (i : C.activeSlots) (g : C.slotFix i)
    (hg : g.val ∈ N.action.left.ker) : C.movingAut i g = 1 := by
  apply MulEquiv.ext
  intro t
  obtain ⟨v,rfl⟩ := C.readSlot_onto i t
  change C.movingAt g.val i i _ _ = _
  rw [movingAt_read]
  change C.activeSeries.action i.1.val g.val (v i.1) i.2 = _
  rw [MonoidHom.mem_ker.mp (C.invisible_active i.1.val hg)]
  rfl

end GI.Vector.Affine.Frame.Chief

end
