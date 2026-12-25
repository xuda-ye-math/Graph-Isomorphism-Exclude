module

public import Isomorphism.LogSquared.MinimalRAM.Balance
public import Isomorphism.LogSquared.MinimalRAM.Proposal

@[expose] public section

/-! # An independent acceptance test for proposed minimal normal subgroups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.MinimalRAM

open GI.LogSquared.QuotientChief GI.RAM.First.Atom GI.Tables GI.ChiefStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical



open GI.LogSquared.QuotientChief QuotientChief.Dispatch

variable {m : ℕ} (c : Cover (Fin m))

def fits (i : Index c) :=
  candidate c i ⊔ level c i = level c (i.val+1)

def mass (i : Index c) :=
  Nat.card (candidate c i) * Nat.card (level c i) =
    Nat.card c.denominator * Nat.card (level c (i.val+1))

def passes (i : Index c) := fits c i ∧ mass c i ∧
  ¬ listGroup (commList c (proposal c i)) ≤ c.denominator

def image (s : List c.group) := (listGroup s).map c.project

def Nonabelian (K : Subgroup c.denote) :=
  (∃ _ : K.Normal, MinimalNormal K) ∧ ¬ IsMulCommutative K

theorem test_comm (i : Index c) :
    listGroup (commList c (proposal c i)) ≤ c.denominator ↔
      IsMulCommutative (image c (proposal c i)) := by
  have t := @commList_eq m c (proposal c i) (candidate_normal c i)
  conv_lhs => rw [t,← c.ker_project]
  rw [← Subgroup.map_eq_bot_iff,Subgroup.map_commutator,
    Subgroup.commutator_eq_bot_iff_le_centralizer,Subgroup.le_centralizer_iff_isMulCommutative]
  rfl

theorem exact_mass (i : Index c) (h : fits c i) :
    candidate c i ⊓ level c i ≤ c.denominator ↔ mass c i :=
  check (between c i) h (saturated c i) (bottom_le c i)

theorem position (i : Index c) (h : passes c i) : Position c i (candidate c i) :=
  ⟨saturated c i,h.1,(exact_mass c i h.1).mpr h.2.1⟩

theorem accepted (i : Index c) (h : passes c i) :
    Nonabelian c (image c (proposal c i)) := by
  have p := position c i h
  have hh : ChiefStep c.denominator (candidate c i) :=
    isolated (between c i) p.spans p.above p.separate (bottom_le c i)
  exact ⟨⟨section_normal,hh.section_minimal⟩,mt (test_comm c i).mpr h.2.2⟩

end GI.LogSquared.MinimalRAM
end
