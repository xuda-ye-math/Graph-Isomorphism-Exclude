module

public import GIReduce.LogSquared.Coordinates.NativeLines
public import GITheory.FPT.Factors
public import GIReduce.LogSquared.Coordinates.NativeRelabel

@[expose] public section

/-!
# Choosing once per orbit before any coordinate restriction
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

variable [Nontrivial N.V] [DecidableEq P]

def orbits : SlotOrbit C.activePerm :=
  SlotOrbit.scan C.activePerm N.gens N.generated C.activeRows C.activeRows_spec.full

variable (O : SlotOrbit C.activePerm)

abbrev useLines (j : O.Rep) := refineSlot C (O.embed j) = true

abbrev stationaryAction (j : O.Rep) := fixed C (O.embed j)

abbrev identity (j : O.Rep) := MonoidHom.id (C.slotFix (O.embed j))

omit [DecidableEq P] in
theorem stationary :
    SlotOrbit.Stationary C.movingSystem O id (identity C O) (stationaryAction C O) := by
  intro j g
  refine ⟨1,fun v => ?_⟩
  rw [Units.val_one,one_smul]
  exact (C.movingSystem.atSlot_apply (O.embed j) g v).symm

def representatives (c : CoverFacts) (main : GI.CFSG) :
    Representatives (M := C.movingSystem) O (stationaryAction C O) (useLines C O) where
  lines j h := (selectedLines C (O.embed j) c main h).val
  good j h := (selectedLines C (O.embed j) c main h).property
  vectors j _ := SlotFrame.tensorRows C (O.embed j)
  spans j _ := SlotFrame.complete C (O.embed j)

def moving (c : CoverFacts) (main : GI.CFSG) :
    Moving (simpleSlots C) :=
  (representatives C O c main).moving (identity C O) (stationary C O) _
    (fun j h => ((refine_iff C (O.embed j)).mp h).1)

theorem moving_iff (c : CoverFacts) (main : GI.CFSG) (x : C.activeSlots) :
    ((moving C O c main).rows x).isSome = true ↔
      refineSlot C (O.embed (O.kind x)) = true :=
  (representatives C O c main).selected x

theorem retained (c : CoverFacts) (main : GI.CFSG) (x : C.activeSlots)
    (hx : ¬ compress C x) (hr : (moving C O c main).rows x = none) :
    Residual C (O.embed (O.kind x)) := by
  apply residual C _ c main
  · rw [← O.kind_target]
    exact mt (stable C x _).mp hx
  · intro h
    have he := (moving_iff C O c main x).mpr h
    rw [hr] at he
    contradiction

end Native
end

end GI.LogSquared.Coordinates
