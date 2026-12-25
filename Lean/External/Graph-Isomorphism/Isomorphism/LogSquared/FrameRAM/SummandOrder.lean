module

public import Isomorphism.LogSquared.FrameRAM.SummandPlan

@[expose] public section

/-! # The cursor removes exactly one simple factor at each live step -/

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
namespace Plan
variable (p : Plan)

abbrev projection (i : p.I) : p.v.G →* p.T i := (coord p.T i).comp p.π

theorem central (k : Fin p.length) :
    (centralizer (hull (p.π (p.seed k)) : Set (∀ i, p.T i))).comap p.π =
      (p.projection (p.index k)).ker := by
  let _ : Finite (∀ i, p.T i) := p.bounded.1
  ext x
  exact gate (p.live k) (minimal_of_atom (free p.T) (p.atom k)).2 (p.π x)

theorem advance (k : Fin p.length) : p.current (k.val + 1) =
    p.current k.val ⊓ (p.projection (p.index k)).ker := by
  rw [current,stage,p.job.succ,Socle.Cursor.step,dite_eq_right (p.active k)]
  exact ((p.stage k.val).eq (p.active k)).trans (congrArg (p.current k.val ⊓ ·) (p.central k))

theorem monotone : Antitone p.current := by
  apply antitone_nat_of_succ_le
  intro j
  rw [current,stage,p.job.succ,Socle.Cursor.step]
  split
  · exact le_rfl
  next h => exact ((p.stage j).eq h).le.trans inf_le_left

theorem different {k l : Fin p.length} (h : k < l) : p.index k ≠ p.index l := by
  intro he
  have hm : p.seed l ∈ p.current l.val := ((p.stage l.val).atom (p.active l)).val.property
  have hr := p.monotone (show k.val + 1 ≤ l.val from h) hm
  rw [p.advance k,he] at hr
  exact p.live l hr.2

theorem injective : Function.Injective p.index := by
  intro k l eq
  rcases lt_trichotomy k l with a|a|a
  · exact (p.different a eq).elim
  · exact a
  · exact (p.different a eq.symm).elim

theorem surjective : Function.Surjective p.index := by
  intro i
  by_contra! hn
  obtain ⟨y,hy⟩ := exists_ne (1 : p.T i)
  obtain ⟨x,hx⟩ := p.onto (Function.update (1 : ∀ j, p.T j) i y)
  have h : ∀ j, j ≤ p.length → x ∈ p.current j := by
    intro j
    induction j with
    | zero => rw [p.initial]; exact fun _ => mem_top _
    | succ j ih =>
      intro hj
      let k : Fin p.length := ⟨j,hj⟩
      rw [p.advance k]
      refine ⟨ih (Nat.le_of_succ_le hj),?_⟩
      change p.π x (p.index k) = 1
      rw [hx,Function.update_of_ne (hn k)]
      rfl
  have e : p.π x = 1 := p.last p.final (h _ le_rfl)
  have hi := congrFun (hx.symm.trans e) i
  rw [Function.update_self] at hi
  exact hy hi

def sites : CoverTable p.I where
  rows := List.ofFn p.index
  all i := List.mem_ofFn.mpr (p.surjective i)
  unique := List.nodup_ofFn.mpr p.injective

@[simp] theorem count : p.sites.rows.length = p.length := List.length_ofFn

def number := Equiv.ofBijective p.index ⟨p.injective,p.surjective⟩
end Plan

end Summand

end Node

end GI.LogSquared.FrameRAM
end
