module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Kernel
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Row transporter lists and stabilizers in the common presentation
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.First.Affine.Chart

namespace Batch

variable (b : Batch)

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
  rfl

theorem hit (g : b.x.N.L) (j : b.x.I) :
    b.roll.action.act b.i g = j ↔ b.x.N.seedAction.act b.I g = b.roll.atRow j := by
  rw [← b.roll.injective.eq_iff,b.roll.equivariant]
  rfl

theorem stable_image : b.stable.map b.u =
    (Sift.stabilizerList b.roll.action b.i b.actual).map b.x.act := by
  unfold stable stabRows
  rw [List.map_pmap]
  exact List.pmap_eq_map (f := ⇑b.x.act) _

end Batch

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h

theorem rows_equal : Seed.Matches Γ (fun i => (b i).roll.action) (fun i => (b i).i)
    (fun i => (b i).x.act) := by
  intro β Δ e k he g z hg hz
  have hm := sameImages (a := fun i => (b i).x.a) (I := fun i => (b i).I) h.shown Δ e k he g z hg hz
  exact hm.congr fun _ => congrArg bit (propext (Batch.images ..).symm)

theorem reach : PermList Γ (fun i => (b i).reach.map (b i).x.act) := by
  have n := Archive.Visible.count h.visible.display.cover
  have size : Num Γ (fun i => Fintype.card (b i).roll.Index) :=
    n.congr (fun i => (Fintype.card_fin _).symm)
  exact Seed.stages (fun i => (b i).roll.action) (fun i => (b i).i)
    (fun i => (b i).x.act) (fun i => (b i).actual) h.visible.total size h.visible.actual
    (fun _ => Sift.orbitReps_length _ _ _) h.rows_equal

theorem stable : PermList Γ (fun i => (b i).stable.map (b i).u) := by
  have w := LabelScheme.Schreier.list (ρ := fun i => (b i).roll.action)
    (x := fun i => (b i).i) (f := fun i => (b i).x.act) h.rows_equal h.visible.total
    (fun i => (b i).reach) h.reach (fun i => (b i).actual) h.visible.actual
  exact Word.congr w fun i => congrArg (Codec.permutation _).list.put (b i).stable_image.symm

theorem reps : PermList Γ (fun i => (b i).reps.map (b i).u) :=
  Solvable.Selection.tails_word (fun i => (b i).H) (fun i => (b i).u)
    (fun i => (b i).stable) (fun i => (b i).testKernel) (fun i => (b i).kernel_iff)
    h.visible.total h.bound h.stable
    (fun i => (b i).x.N.A.row_index (b i).x.N.η (b i).roll (b i).i) h.equal

set_option maxHeartbeats 600000 in
theorem generators : PermList Γ (fun i => (b i).kernel.map (b i).u) := by
  have hs := Solvable.Selection.small_word (fun i => (b i).H) (fun i => (b i).u)
    (fun i => (b i).stable) (fun i => (b i).testKernel) (fun i => (b i).kernel_iff)
    h.visible.total h.bound h.stable
    (fun i => (b i).x.N.A.row_index (b i).x.N.η (b i).roll (b i).i) h.equal
  exact hs

end Surface

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

