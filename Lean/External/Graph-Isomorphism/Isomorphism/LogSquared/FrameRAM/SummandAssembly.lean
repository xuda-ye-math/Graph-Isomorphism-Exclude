module

public import Isomorphism.LogSquared.FrameRAM.SummandSlotLetters
public import Isomorphism.LogSquared.FrameRAM.RegularRead

@[expose] public section

/-! # Assemble the displayed factors with the current solvable coordinate -/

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
open GI.Vector.Homogeneous.Split.Atoms
open GI.Quartic.Large.Linear.Jobs.VectorRAM.Core.Visible
open GI.LogSquared.CoreRAM Subgroup
namespace Summand
open GI.LogSquared.Wide.Wire GI.RAM.ShortRead GI.RadicalFree

structure Assembly where
  s : Division
  main : CFSG
  c : CoverFacts
  cp : s.v.v.P.inPrime s.v.p
  l : List s.group
  top : listGroup l = ⊤

namespace Assembly
variable (a : Assembly)
abbrev atSite (j : a.s.live) : Slot := ⟨a.s,j,a.main,a.c,a.cp⟩
abbrev pairs := a.s.pair a.main a.c a.cp
abbrev T (j : a.s.live) := (a.pairs j).position
abbrev axis := a.s.productAxes a.main a.c a.cp
abbrev product := a.s.product a.main a.c a.cp
abbrev G := Paired.product a.pairs a.s.π.ker
abbrev N := a.s.v.degree
abbrev defect := a.s.defectRows a.l

def natural (n : ℕ) : CoverTable (Fin n) where
  rows := List.ofFn id
  all i := List.mem_ofFn.mpr ⟨i,rfl⟩
  unique := List.nodup_ofFn.mpr Function.injective_id

theorem natural_rank {n : ℕ} (j : Fin n) : Roster.rank (natural n) j = j.val := by
  let k := j.cast (List.length_ofFn (f := @id (Fin n))).symm
  have e : (natural n).rows.get k = j := by
    simp only [natural,List.get_eq_getElem,List.getElem_ofFn,k,id_eq]
    rfl
  exact (congrArg (Roster.rank (natural n)) e.symm).trans (Roster.rank_at (natural n) k)

def order : RegularOrder (fun j => ↥(a.T j)) (Fin a.N) :=
  ⟨a.s.order,fun j => (a.atSite j).labels,natural a.N⟩

structure Read (Γ : Formula.Context α) (a : α → Assembly) : Prop where
  degree : Num Γ (fun i => (a i).N)
  count : Num Γ (fun i => (a i).s.order.rows.length)
  radical : PermList Γ (fun i => (a i).s.radicalRows.map (a i).s.act)
  defect : PermList Γ (fun i => (a i).defect.map (a i).s.act)
  slots : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, (a (e i)).s.live, Num Δ (fun i => Roster.rank (a (e i)).s.order (j i)) →
      Slot.Read Δ (fun i => (a (e i)).atSite (j i))

theorem build {s : α → Division} {main : CFSG} (h : Division.Read Γ main s)
    (c : CoverFacts) (facts : PolarFacts)
    (cp : ∀ i, (s i).v.v.P.inPrime (s i).v.p)
    (l : ∀ i, List (s i).group) (top : ∀ i, listGroup (l i) = ⊤)
    (hl : PermList Γ (fun i => (l i).map (s i).act)) :
    Read Γ (fun i => ⟨s i,main,c,cp i,l i,top i⟩) := by
  refine ⟨h.degree,h.size,h.radical,h.defect l hl,?_⟩
  intro β Δ e inc
  exact (h.pull inc).slot c facts (fun i => cp (e i)) (fun i => l (e i))
    (fun i => top (e i)) (Word.pull hl e inc.port inc.value)
end Assembly

end Summand

end Node

end GI.LogSquared.FrameRAM
end
