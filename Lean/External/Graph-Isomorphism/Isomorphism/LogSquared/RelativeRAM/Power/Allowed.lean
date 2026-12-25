module

public import Isomorphism.LogSquared.RelativeRAM.Power.Board

@[expose] public section

/-! # Keeping the listed permutations in their original order -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
section Lists
variable {A B C : Type}

theorem filter_words (l : List A) (f : A → Option B) (e : B → C) :
    (l.filterMap f).map e = l.flatMap (fun x => (f x).toList.map e) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.flatMap_cons]
    cases f x <;> simp [ih]

theorem head_table (l : List A) (a : A) (r : List A) (e : A → B) (h : l = a :: r) :
    ∃ i : Fin (l.map e).length, i.val = 0 ∧ (l.map e).get i = e a := by
  subst l
  exact ⟨⟨0,Nat.succ_pos _⟩, rfl, rfl⟩
end Lists

namespace Board
variable (b : Board)
abbrev accept (l : List b.U) := Star.allowed b.t l
abbrev key (v : b.Match) := v.σ⁻¹
abbrev keys (l : List b.U) := (b.accept l).map b.key
end Board

namespace ScanGrid
variable {b : α → Board} (h : ScanGrid Γ b)
include h

theorem admit (g : ∀ i, (b i).U) (hg : Scan.Table Γ g) :
    PermList Γ (fun i => (Star.admit (b i).t (g i)).toList.map (b i).key) := by
  have yes := (PermList.empty (Γ := Γ) (fun i => (b i).n)).cons hg
  have no := PermList.empty (Γ := Γ) (fun i => (b i).n)
  apply Word.congr (Word.iteEq (h.test g hg) (Num.const Γ 1) yes no)
  intro i
  dsimp only
  by_cases e : (b i).edge (g i)
  · rw [bit_true e,ite_eq_left rfl,Star.admit,dite_eq_left e]
    simp [Board.key]
  rw [bit_false e,ite_eq_right (by decide : (0 : ℕ) ≠ 1),Star.admit,dite_eq_right e]
  rfl

theorem allowed (l : ∀ i, List (b i).U) (hl : PermList Γ l) :
    PermList Γ (fun i => (b i).keys (l i)) := by
  let n := fun i => (l i).length
  have w := (h.pull (e := Sigma.fst) (Δ := Γ.bindFin n) ⟨some,fun _ _ => rfl⟩).admit
    (fun j => (l j.1).get j.2) ((hl.liftFin n).get (h.count.liftFin n) (Num.finIndex Γ n))
  have all := Atom.Probe.collect (l := l) (n := fun i => (b i).n)
    (fun i g => (Star.admit (b i).t g).toList.map (b i).key) hl.count w
  exact Word.congr all fun i => congrArg (Codec.permutation _).list.put
    (filter_words (l i) (Star.admit (b i).t) (b i).key).symm

end ScanGrid

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
