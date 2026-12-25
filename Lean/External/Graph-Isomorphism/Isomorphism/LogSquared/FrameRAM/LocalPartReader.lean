module

public import Isomorphism.LogSquared.FrameRAM.LocalPartInner

@[expose] public section

/-! # Reading the unique restriction of an admitted element to the high subgroup -/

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
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open Submodule
variable [∀ i, (S i).Normal]
namespace Member
variable (m : Member Γ S) (d : Paired Γ f) (e : ∀ i, (a i).Splits (S i))
include m d e

theorem resolve (hg : Label Γ g) (x : ∀ i, S i)
    (he : ∀ i (y : S i), x i = y ↔ DualAxis.loud (a i).act (S i) (g i) =
      DualAxis.loud (a i).act (S i) y.val) :
    Label Γ (a := fun i => (a i).cut (S i)) x := by
  let b := fun i => (a i).cut (S i)
  let n := fun i => (b i).order
  let l := fun z : Σ i, Fin (n i) => (b z.1).labels.rows.get z.2
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  let _ : ∀ z : Σ i, Fin (n i), (S z.1).Normal := fun z => inferInstance
  have u := (m.pull inc).compare (d.lift n) (fun z : Σ i, Fin (n i) => e z.1)
    (g := fun z : Σ i, Fin (n i) => g z.1) (hg.liftFin n) l (numbered _)
  apply row (L := fun i => (b i).labels) (b := x) (m.cut d).order
  exact u.congr fun z => congrArg bit (propext (he z.1 (l z)).symm)

end Member

open GI.Linear
variable {p r : α → ℕ} {k : ∀ i, High (a i).G (p i) (r i)}

theorem Paired.reader [∀ i, IsSemisimpleModule (Family.algebra (a i).act) (a i).V]
    (d : Paired Γ f) (hr : Num Γ r)
    (hi : ∀ i, Function.Injective (a i).act) (x : ∀ i, innerPreimage (a i).act (k i).E)
    (hx : Label Γ (a := a) (fun i => (x i).val)) :
    Label Γ (a := fun i => (a i).cut (k i).E)
      (fun i => Detect.reader (a i).act (k i) (hi i) (x i)) := by
  have e (i : α) : (a i).Splits (k i).E := by
    have := restrict_normal (a i).act (k i).E
    exact DualAxis.split _
  exact (d.high hr k).resolve d e hx _ (fun i => Detect.read_iff (a i).act (k i) (hi i) (x i))
end Local

end Node

end GI.LogSquared.FrameRAM
end
