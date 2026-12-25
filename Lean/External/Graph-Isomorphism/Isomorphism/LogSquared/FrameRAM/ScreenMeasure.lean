module

public import Isomorphism.LogSquared.FrameRAM.PairBound
public import Isomorphism.LogSquared.FrameRAM.MarkFilter

@[expose] public section

/-! # The alignment test selects both the answer and its list of recursive dimensions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
open GI.LogSquared.Positions GI.Service
namespace Sheet
variable {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    (m : ∀ z : b.Hit, Grid D z)

def issued : List ℕ :=
  match e : b.reply.answer with
  | none => []
  | some c => (m ⟨c,e⟩).children

theorem issued_bound : ∀ n ∈ issued m, n ≤ b.node.v.d := by
  unfold issued
  split
  · exact fun _ h => (List.not_mem_nil h).elim
  · exact Grid.bounded _

theorem issued_mass (c₀ : ℕ) :
    ((issued m).map fun n => mass n c₀ (fun i => 2*b.node.v.P.w i)
      (Finset.univ \ b.B)).sum ≤
      2^rowBits b.node.z * (5 * mass b.node.v.d c₀ (fun i => 2*b.node.v.P.w i) Finset.univ) := by
  unfold issued
  split
  · exact Nat.zero_le _
  · exact Grid.charge _ _

end Sheet

structure FilterRun (v : Node) (B : Finset v.v.P.I) where
  s : List v.H
  correct : listGroup s = v.cutGroup B
  reply : Stack.Reply (v.alignSet (v.cutGroup B))
  l : List v.v.P.I
  D : v.Book l
  m : ∀ z : (⟨v,B,s,correct,reply⟩ : Sheet).Hit, Sheet.Grid D z
  main : CFSG
  meet : v.Meets
  n : ℕ
  hi : (v.cutGroup B).index ≤ n

namespace FilterRun
variable {v : Node} {B : Finset v.v.P.I} (r : FilterRun v B)

abbrev board : Sheet := ⟨v,B,r.s,r.correct,r.reply⟩

def result : v.Filtered B :=
  Sheet.screen r.main (s := r.board) r.D r.meet r.n r.hi (fun z => (r.m z).matrix)

def children := Sheet.issued (b := r.board) r.m

theorem bounded : ∀ n ∈ r.children, n ≤ v.v.d :=
  Sheet.issued_bound (b := r.board) r.m

theorem charge (c₀ : ℕ) :
    (r.children.map fun n => mass n c₀ (fun i => 2*v.v.P.w i) (Finset.univ \ B)).sum ≤
      2^Sheet.rowBits v.z * (5 * mass v.v.d c₀ (fun i => 2*v.v.P.w i) Finset.univ) :=
  Sheet.issued_mass (b := r.board) r.m c₀

end FilterRun

end Node

end GI.LogSquared.FrameRAM
end
