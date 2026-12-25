module

public import Isomorphism.LogSquared.FrameRAM.LocalWidth

@[expose] public section

/-! # Uniform dimension and width computations on chart tables -/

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
namespace Read
variable {a : α → Space} (d : Read Γ a)
include d

theorem sample : Column Γ (a := a) (fun i => (a i).sample) := by
  let z := Num.const Γ 0
  let u := Num.const Γ 1
  exact (d.zero.iteEq z (u.iteLt d.degree u z) z).congr fun i =>
    (Roster.rank_at (a i).vectors (a i).probe).symm

theorem base : Num Γ (fun i => (a i).base) := by
  let n := fun i => (a i).degree
  exact Meter.maximum (Num.const Γ 2) (population (fun i => (a i).vectors) d.degree
    (fun i => (a i).onLine (a i).sample)
    (d.line (Δ := Γ.bindFin n) (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩
      (fun z => (a z.1).sample) (fun z => (a z.1).vectors.rows.get z.2)
      (d.sample.liftFin n) (numbered _)))

theorem dim : Num Γ (fun i => finrank (a i).F (a i).V) :=
  (logarithm d.degree d.base (fun _ => Nat.lt_of_lt_of_le (by decide : 1 < 2)
    (le_max_left _ _))).congr fun i => (a i).dimensionAndWidth.1

theorem width : Num Γ (fun i => (a i).width) := by
  have h := logarithm d.degree d.base (fun _ => Nat.lt_of_lt_of_le
    (by decide : 1 < 2) (le_max_left _ _))
  exact (h.mul (Cap.log_num d.base)).congr fun i => (a i).dimensionAndWidth.2

end Read
end Local

end Node

end GI.LogSquared.FrameRAM
end
