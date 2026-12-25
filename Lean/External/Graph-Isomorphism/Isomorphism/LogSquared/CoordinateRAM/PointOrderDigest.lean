module

public import Isomorphism.LogSquared.CoordinateRAM.PointOrderReply

@[expose] public section

/-! # Encode a complete list of solutions as one right coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

namespace Presentation
open Atom GI.Service.Domain.Ordered
variable (v : α → View) (s : ∀ a, List (v a).G) (x : ∀ a, (v a).X)
    (u : ∀ a, (v a).G)

open GI.FiniteAlgebra.Transport

def digest {G : Type} [Group G] (l : List G) : Option (GeneratorCoset G) :=
  l.head?.map fun u => ⟨l.map (· * u⁻¹),u⟩

theorem digest_exact {G : Type} [Group G] {r : Option (GeneratorCoset G)}
    (l : List G) (e : ∀ g, g ∈ l ↔ g ∈ answers r) :
    answers (digest l) = answers r := by
  cases l with
  | nil =>
    ext g
    rw [← e]
    exact iff_of_false (fun h => h) List.not_mem_nil
  | cons w t =>
    have hw := (e w).mp List.mem_cons_self
    cases r with
    | none => exact False.elim hw
    | some a =>
      let H := listGroup a.generators
      change w ∈ RightSet H a.rep at hw
      have hs : ∀ g, g ∈ w::t ↔ g ∈ RightSet H w := by
        intro g
        rw [← rightSet_eq_of_mem hw]
        exact e g
      change RightSet (listGroup ((w::t).map (· * w⁻¹))) w = RightSet H a.rep
      rw [rightSet_eq_of_mem hw]
      apply congrArg (fun K => RightSet K w)
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        intro x hx
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
        exact mem_rightSet.mp ((hs g).mp hg)
      intro g hg
      exact Subgroup.subset_closure (List.mem_map.mpr
        ⟨g*w,(hs _).mpr ((mul_mem_rightSet _ _ _).mpr hg),mul_inv_cancel_right _ _⟩)

theorem digest_read (hn : Num Γ (fun a => (v a).n))
    (hs : PermList Γ (fun a => (s a).map (v a).act)) :
    Word Γ (fun a => Solvable.reply (v a).act (digest (s a))) := by
  let z := fun a => ((s a).head?).getD 1
  have top : PermList Γ (fun a => (s a).head?.toList.map (v a).act) := by
    apply Word.congr (Probe.first hs hn)
    intro a
    dsimp only
    cases s a <;> rfl
  have hz := Probe.defaultOne v (fun a => (s a).head?) hn top
  have hi : Scan.Table Γ (fun a => (v a).act (z a)⁻¹) := hz.inv hn
  have inv : Scan.Table Γ (fun a => (v a).act ((z a)⁻¹)) :=
    Word.congr hi (fun a => by simp only [map_inv])
  have hl := Probe.translate v s (fun a => (z a)⁻¹) hn hs inv
  apply (Word.iteEq (Probe.length v s hs) (Num.const Γ 0) (Word.bit Γ false)
    ((Word.bit Γ true).append (Word.append hl hz))).congr
  intro a
  dsimp only [z]
  cases s a with
  | nil => rfl
  | cons g l => rw [List.length_cons,ite_eq_right (Nat.succ_ne_zero _)]; rfl

end Presentation

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
