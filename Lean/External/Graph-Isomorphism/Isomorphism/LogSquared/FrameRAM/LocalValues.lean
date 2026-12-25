module

public import Isomorphism.LogSquared.FrameRAM.LocalLookup

@[expose] public section

/-! # Recover the actual output of each group and vector operation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
variable {a : α → Space} {x y z : ∀ i, (a i).V} {g h : ∀ i, (a i).G}
namespace Read
variable (s : Read Γ a)
include s

theorem mul (hg : Label Γ g) (hh : Label Γ h) :
    Label Γ (fun i => g i * h i) := by
  let n := fun i => (a i).order
  apply row (L := fun i => (a i).labels) s.order
  exact s.product (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => g z.1) (fun z => h z.1) (fun z => (a z.1).labels.rows.get z.2)
    (hg.liftFin n) (hh.liftFin n) (numbered _)

theorem add (hx : Column Γ x) (hy : Column Γ y) :
    Column Γ (fun i => x i + y i) := by
  let n := fun i => (a i).degree
  apply row (L := fun i => (a i).vectors) s.degree
  exact s.plus (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => x z.1) (fun z => y z.1) (fun z => (a z.1).vectors.rows.get z.2)
    (hx.liftFin n) (hy.liftFin n) (numbered _)

theorem move (hg : Label Γ g) (hx : Column Γ x) :
    Column Γ (fun i => (a i).act (g i) (x i)) := by
  let n := fun i => (a i).degree
  apply row (L := fun i => (a i).vectors) s.degree
  exact s.image (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
    (fun z => g z.1) (hg.liftFin n) (fun z => x z.1) (fun z => (a z.1).vectors.rows.get z.2)
    (hx.liftFin n) (numbered _)

theorem one : Label Γ (a := a) (fun _ => 1) := by
  let n := fun i => (a i).order
  let v := fun z : Σ i, Fin (n i) => (a z.1).labels.rows.get z.2
  have d := numbered (Γ := Γ) (fun i => (a i).labels)
  apply row (L := fun i => (a i).labels) s.order
  apply (s.product (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ v v v d d d).congr
  intro z
  exact congrArg bit (propext ⟨fun e => (mul_left_cancel (e.trans (mul_one _).symm)).symm,
    fun e => (congrArg (v z * ·) e.symm).trans (mul_one _)⟩)

theorem zero : Column Γ (a := a) (fun _ => 0) := by
  let n := fun i => (a i).degree
  let v := fun z : Σ i, Fin (n i) => (a z.1).vectors.rows.get z.2
  have d := numbered (Γ := Γ) (fun i => (a i).vectors)
  apply row (L := fun i => (a i).vectors) s.degree
  apply (s.plus (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩ v v v d d d).congr
  intro z
  exact congrArg bit (propext ⟨fun e => (add_left_cancel (e.trans (add_zero _).symm)).symm,
    fun e => (congrArg (v z + ·) e.symm).trans (add_zero _)⟩)

end Read
end Local

end Node

end GI.LogSquared.FrameRAM
end
