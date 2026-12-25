module

public import Isomorphism.LogSquared.RelativeRAM.Series.Terminal

@[expose] public section

/-! # Exposing the first remaining chief factor -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeCascade

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep Factors.FirstLayer
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

structure Section (x : Fiber) where
  B : Subgroup x.H
  U : Subgroup x.H
  [normalB : B.Normal]
  [normalU : U.Normal]
  K : Tables.Fixed.Factor x.s B U
  tail : Chain x.H x.s U
  narrow : (Chain.step K tail).narrow x.X.N
  product : (Chain.step K tail).sizes.prod ≤ allowance x ^ 4
  n : ℕ
  pos : 1 ≤ n
  rows : n ≤ allowance x ^ 4
  ρ : RightAction x.H (Fin n)
  kernel : B ≤ ρ.toPerm.ker
  M : Cells x.H n
  fixed : (x.μ.comp x.D.embed).ker ≤ B
  legal : x.Legal ρ M

attribute [instance] Section.normalB Section.normalU

namespace Section
variable {x : Fiber} (v : Section x)
abbrev node : Node x := ⟨v.B,.step v.K v.tail,v.narrow,v.product,v.n,v.pos,v.rows,v.ρ,v.kernel,v.M,v.fixed,v.legal⟩
abbrev remainder := TablesRun.Refinement.tape x.D.base.action v.tail
abbrev radix := Tables.Fixed.Factor.radix v.B v.U

theorem cut : max v.radix v.tail.sizes.prod ≤ allowance x ^ 4 := by
  have := x.D.finite
  exact (Chain.step_mass v.K v.tail).trans v.product

theorem series : v.node.series =
    Driver.frame (TablesRun.Refinement.nodeCode x.D.base.action v.K.lower) ++
    (Driver.frame (TablesRun.Refinement.nodeCode x.D.base.action v.K.upper) ++ v.remainder) := by
  rw [node,Node.series,TablesRun.Refinement.tape,TablesRun.Refinement.record,List.append_assoc]

theorem nonempty : v.node.series ≠ [] := by
  rw [v.series,Driver.frame_word]
  intro h
  have e := congrArg List.length h
  rw [List.length_append,List.length_append,Codec.nat_length,List.length_nil] at e
  omega

end Section

namespace Node
variable {x : Fiber} (u : Node x)

theorem expose (h : u.series ≠ []) : ∃ v : Section x, v.node = u := by
  cases u with
  | mk B C narrow product n pos rows ρ kernel M fixed legal =>
    cases C with
    | top => exact (h rfl).elim
    | step K tail => exact ⟨⟨_,_,K,tail,narrow,product,n,pos,rows,ρ,kernel,M,fixed,legal⟩,rfl⟩

def head (h : u.series ≠ []) := (u.expose h).choose
theorem head_node (h : u.series ≠ []) : (u.head h).node = u := (u.expose h).choose_spec

end Node

end GI.LogSquared.Wide.Wire.RelativeCascade
end
