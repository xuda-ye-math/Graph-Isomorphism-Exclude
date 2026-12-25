module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Coordinates
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Split.Protocol

@[expose] public section

/-!
# Filling the entire attachment table in the order of the semantic requests
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Presentation

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

variable (i : ∀ a, (x a).I) (hi : Num Γ (fun a => (i a).val))

include hi

theorem blockBasis :
    Word Γ (fun a => Codec.nat.list.list.put (linearRows ((x a).F (i a)) id)) :=
  (h.cut i hi).congr (fun a => ((x a).block_basis (i a)).symm)

theorem source :
    Word Γ (fun a => Codec.nat.list.put ((x a).sibling (i a) (i a)).source) := by
  have hv := applyMatrix h.data (fun a => (x a).S.cut (i a)) (fun a => (x a).pair.source)
    (h.cut i hi) h.data.source
  exact hv.congr fun a => congrArg Codec.nat.list.put
    ((x a).block_value (i a) ((x a).A.left (x a).S (i a) (x a).pair)).symm

variable (j : ∀ a, (x a).I) (hj : Num Γ (fun a => (j a).val))

include hj

theorem target :
    Word Γ (fun a => Codec.nat.list.put ((x a).sibling (i a) (j a)).target) := by
  let g := fun a => (x a).A.align (x a).S (i a) (j a)
  let T := fun a => (x a).N.action.act (g a)⁻¹
  have hg := h.alignment i hi j hj
  have inv : Scan.Table Γ (fun a => (x a).carrier (g a)⁻¹) := by
    apply Word.congr (hg.inv h.data.degree)
    intro a
    exact congrArg (Codec.permutation _).put (map_inv (x a).carrier (g a)).symm
  have hw := applyMatrix h.data T (fun a => (x a).pair.target)
    (matrix h.data (fun a => (g a)⁻¹) inv) h.data.target
  apply (applyMatrix h.data (fun a => (x a).S.cut (i a))
    (fun a => T a (x a).pair.target) (h.cut i hi) hw).congr
  intro a
  let b := (x a).A.right (x a).S (i a) (j a) (x a).pair
  have he := (x a).block_value (i a) b
  dsimp only [b] at he
  rw [(x a).wanted] at he
  exact congrArg Codec.nat.list.put he.symm

theorem pair : Jobs.Transport.Data Γ (fun a => (x a).sibling (i a) (j a)) :=
  ⟨h.data.measure,h.data.header,h.data.points,h.blockBasis i hi,h.blockEntries i hi,
    h.blockRoots i hi,h.source i hi,h.target i hi j hj⟩

theorem one :
    Plays Γ (fun a => (x a).cellLog (i a,j a))
      (fun a => vectorReply (x a).N ((x a).cells (i a) (j a)).data) :=
  shifted (x := x) i j (h.pair i hi j hj) (h.alignment i hi j hj)

omit hi hj in
theorem table : Plays Γ (fun a => (x a).tableLog) (fun a => (x a).array) := by
  have entries : Batch.Pairs Γ (n := fun a => (x a).b)
      (fun a => (x a).indexed) (fun a => (x a).encoded) := by
    intro β Δ e r hr u v hu hv
    have hh := h.pull (Δ := Δ) e r hr
    exact hh.one (fun a => (x (e a)).point (u a)) (hh.point u hu)
      (fun a => (x (e a)).point (v a)) (hh.point v hv)
  exact (Plays.square h.size entries).congr (fun a => (x a).indexed_log) (fun a => (x a).packed)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
