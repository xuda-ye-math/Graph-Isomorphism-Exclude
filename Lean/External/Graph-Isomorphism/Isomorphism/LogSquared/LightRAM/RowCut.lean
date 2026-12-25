module

public import Isomorphism.LogSquared.LightRAM.Child
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Branches

@[expose] public section

/-! # Observation kernel and ordered cosets of the actual row stabilizer -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed

structure RowCut where
  x : Job
  i : x.Index

namespace RowCut

variable (b : RowCut)

abbrev I := b.x.row b.i
abbrev roll := b.x.z.p
abbrev stab := b.roll.action.stabilizer b.i
abbrev u := b.x.act.comp b.stab.subtype
abbrev K := b.x.N.A.complement b.I
abbrev M := b.x.localGroup b.i
abbrev f := b.x.localAct b.i
abbrev χ := b.x.N.A.watcher b.x.N.η b.roll b.i
abbrev H := b.χ.ker
abbrev lift := b.x.N.A.stabMap b.x.N.η b.roll b.i
abbrev kept := b.x.N.A.kept b.I
abbrev part (g : b.H) :=
  b.x.N.A.part b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g

abbrev remainder (g : b.H) :=
  b.x.N.A.remaining b.I b.lift (b.x.N.A.rowStable b.x.N.η b.roll b.i) g

abbrev independent := b.x.N.A.independent b.x.N.R.domain b.x.N.R.positions b.x.N.R.ambient b.I

theorem complete : listGroup b.independent = b.K :=
  b.x.N.A.independent_group _ _ _ b.x.N.R.complete b.x.N.R.ambient_top b.I

abbrev actual := b.x.N.R.actual
abbrev reach := Sift.orbitReps b.roll.action b.i b.actual
abbrev stable := stabRows b.actual b.roll.action b.i
abbrev kernel := b.x.N.A.kernelList b.x.N.η b.roll b.i b.actual
abbrev testKernel (g : b.stab) := decide (b.χ g = 1)
theorem kernel_iff (g : b.stab) : b.testKernel g ↔ g ∈ b.H :=
  by rw [testKernel,decide_eq_true_eq]; rfl
abbrev bound := 48^b.I.card
abbrev reps := tails b.H b.testKernel b.kernel_iff b.stable b.bound

theorem images (g z : b.x.N.L) :
    b.roll.action.act b.i g = b.roll.action.act b.i z ↔
      b.x.N.seedAction.act b.I g = b.x.N.seedAction.act b.I z := by
  rw [← b.roll.injective.eq_iff,b.roll.equivariant,b.roll.equivariant]

theorem hit (g : b.x.N.L) (j : b.x.Index) :
    b.roll.action.act b.i g = j ↔ b.x.N.seedAction.act b.I g = b.roll.atRow j := by
  rw [← b.roll.injective.eq_iff,b.roll.equivariant]

theorem stable_image : b.stable.map b.u =
    (Sift.stabilizerList b.roll.action b.i b.actual).map b.x.act := by
  unfold stable stabRows
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑b.x.act) _

abbrev inside := internalGenerators b.H b.kernel
  (b.x.N.A.kernelList_spec b.x.N.η b.roll b.i b.actual b.x.N.R.actual_top).1

abbrev inner := b.u.comp b.H.subtype

abbrev next := b.x.N.A.projectedGenerators b.x.N.η b.roll b.i b.actual b.x.N.R.actual_top

theorem numbered : b.inside.map b.inner = b.kernel.map b.u := Prime.internal_map _ _ _ _

set_option maxHeartbeats 1200000 in
theorem projected : b.next.map (b.x.actualParent b.i) =
    b.inside.map (fun g => b.x.amb (b.remainder g).val) := by
  exact List.map_map

abbrev accepts (j : b.x.Index) (g : b.x.N.L) := decide (b.roll.action.act b.i g = j)

abbrev anchor (j : b.x.Index) := anchorRow b.actual b.roll.action b.i j

abbrev branches (j : b.x.Index) := b.x.N.A.branches b.x.N.η b.roll b.i j b.actual

def offset (g : b.x.N.L) (r : b.stab) : GeneratorCoset b.x.N.L :=
  ⟨b.kernel.map b.stab.subtype,r.val * g⟩

set_option maxHeartbeats 1800000 in
theorem enum (j : b.x.Index) :
    b.branches j = match b.anchor j with
    | none => []
    | some g => b.reps.map (b.offset g) := by
  unfold branches Layout.branches Family.cutBranches branchCosets anchor
  cases anchorRow b.actual b.roll.action b.i j <;> rfl

theorem empty (j : b.x.Index) (e : b.anchor j = none) : b.branches j = [] := by
  rw [b.enum j, e]

theorem success (j : b.x.Index) (g : b.x.N.L) (e : b.anchor j = some g) :
    b.branches j = b.reps.map (b.offset g) := by
  rw [b.enum j, e]

end RowCut

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
