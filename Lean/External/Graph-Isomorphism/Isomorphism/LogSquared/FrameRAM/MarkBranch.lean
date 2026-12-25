module

public import Isomorphism.LogSquared.FrameRAM.MarkAnswers

@[expose] public section

/-! # Intersect the selected columns within each silent coset and merge the surviving branches -/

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
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) (x : b.Mark) (t : b.group)


open Coupling
variable {D w} (M : Matrix D w)
    (f : ∀ p : Pair b.group, p.Reply)

def Matrix.branch :=
  (Coupling.combine (some ⟨b.kernel,t⟩) ((roster (b := b) D).map fun i => M.entry i t)).run f

theorem Matrix.branch_iff (g : b.group) :
    g ∈ answers (M.branch t f) ↔ g*t⁻¹ ∈ b.silent ∧ g ∈ w.tests := by
  rw [Matrix.branch,Coupling.combine_iff]
  change g*t⁻¹ ∈ listGroup b.kernel ∧ _ ↔ _
  rw [b.generates]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h i
    exact ((M.exact i t g).mp (h _ (List.mem_map_of_mem (f := fun j => M.entry j t)
      (D.all _ _ _ i)))).2
  rintro h u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  apply (M.exact i t g).mpr
  have he := b.fixedMark _ hs i
  rw [RightAction.act_mul,RightAction.act_eq_iff,inv_inv] at he
  exact ⟨he.symm,h i⟩

theorem assemble {G : Type} [Group G] (L : Subgroup G) (s : List G) (hc : Covers L s)
    (action : G → Option (GeneratorCoset G)) (T : Set G) (cl : TernaryClosed T)
    (ok : ∀ t g, g ∈ answers (action t) ↔ g*t⁻¹ ∈ L ∧ g ∈ T) :
    answers (GeneratorCoset.merge (s.map action)) = T := by
  apply Prefix.union_map _ _ _ cl
  intro g
  constructor
  · rintro ⟨t,_,ht⟩
    exact ((ok t g).mp ht).2
  intro h
  obtain ⟨t,ht,e⟩ := hc g
  exact ⟨t,ht,(ok t g).mpr ⟨e,h⟩⟩

def Matrix.finish (n : ℕ) (hn : b.K.index ≤ n) : TestResult w where
  answer := GeneratorCoset.merge ((w.reps n).map fun g => M.branch g f)
  correct := by
    have ht : TernaryClosed w.tests := Batch.rowSet_closed b.lifts (b.node.inside b.B)
      b.marks (Batch.outsideSource b.R b.K b.node.left) w.success.inside
    exact assemble b.silent (w.reps n) (w.cover n hn).2 (fun g => M.branch g f)
      w.tests ht (fun t g => M.branch_iff t f g)

def requests (D : b.node.Book l) (w : b.Hit) :=
  (roster (b := b) D).flatMap fun i => (w.turns D i).map (fun g => (i,g))

theorem requests_length (D : b.node.Book l) (w : b.Hit) :
    (requests D w).length ≤ (roster (b := b) D).length ^ 2 := by
  rw [requests,List.length_flatMap,pow_two]
  apply (List.sum_le_length_nsmul _ (roster (b := b) D).length ?_).trans
  · simp only [List.length_map,smul_eq_mul]
    exact le_rfl
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  rw [List.length_map]
  exact (w.visits D i).1

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
