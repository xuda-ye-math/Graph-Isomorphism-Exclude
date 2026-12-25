module

public import Isomorphism.LogSquared.ModelRAM.Alternating

@[expose] public section

/-! # The symplectic group in its actual pair-indexed presentation -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open Matrix
open scoped MatrixGroups
open _root_.CFSG.Open
variable {u : α → Format} {n : α → ℕ}

theorem symplectic_table (s : Space Γ u (fun i => n i+n i)) (hn : Num Γ n)
    (pos : ∀ i, 0 < n i) :
    CoordinateTable Γ u (fun i => n i+n i) (fun i => sp (u i) (n i))
      (fun i => symplecticMap (u i) (n i)) := by
  let w := s.generalTable (fun i => Nat.add_pos_left (pos i) _) (fun i => pairEquiv (n i))
  let k := fun i => (gl (u i) (pairEquiv (n i))).n
  let P := fun i (g : GL (Fin (n i) ⊕ Fin (n i)) (u i).K) =>
    g.valᵀ * Models.gram (n i) (u i).K * g.val = Models.gram (n i) (u i).K
  have a := w.entries
  have d := s.lift k
  have b := (gram_grid s.field hn).lift k
  have t := (((a.transpose d).mul b d).mul a d).eq b d
  have e := w.close (fun i g => decide (P i g)) P (fun _ _ => decide_eq_true_iff)
    (t.congr fun z => congrArg bit (propext ((gram_test (u z.1) (n z.1)
      ((gl (u z.1) (pairEquiv (n z.1))).rows.get z.2)).trans decide_eq_true_iff.symm)))
  exact e

end GI.LogSquared.Wide.Wire.ModelPlay
end
