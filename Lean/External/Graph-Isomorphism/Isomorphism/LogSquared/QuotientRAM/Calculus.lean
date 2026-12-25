module

public import Isomorphism.LogSquared.QuotientRAM.Orders
public import GIMachine.First.Image.Membership

@[expose] public section

/-! # Stabilizers and short generating lists in an arbitrary permutation domain -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Calculus
open GI.Sift

def domain (m : ℕ) : Atom.View where
  G := Perm m
  X := Fin m
  D := ⟨RightAction.ofPerm (MonoidHom.id (Perm m)),by
    rw [RightAction.toPerm_ofPerm]
    exact Function.injective_id,List.finRange m,List.mem_finRange,List.nodup_finRange _⟩
  n := m
  e := Equiv.refl _
  order := List.map_id _

theorem act (m : ℕ) : (domain m).act = MonoidHom.id (Perm m) := by
  change (Equiv.refl (Fin m)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm (MonoidHom.id (Perm m))).toPerm = _
  rw [RightAction.toPerm_ofPerm]
  rfl

theorem list_act (s : List (Perm m)) : s.map (domain m).act = s := by
  rw [act]
  exact List.map_id _

def fixed (s : List (Perm m)) (xs : List (Fin m)) : List (Perm m) :=
  fastPointwise (domain m).D.ρ xs (List.finRange m) s

theorem fixed_iff (s : List (Perm m)) (xs : List (Fin m)) (g : Perm m) :
    g ∈ listGroup (fixed s xs) ↔ g ∈ listGroup s ∧ ∀ x ∈ xs, g x = x := by
  have h := fastPointwise_correct (s := s) (domain m).D.ρ xs (List.finRange m)
    (isBase_of_faithful _ (domain m).D.faithful _
      (fun x => List.mem_append_right _ (List.mem_finRange x)) _) g
  refine h.trans (and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => ?_)
  change g⁻¹ x = x ↔ g x = x
  constructor
  · intro e
    exact (congrArg g e.symm).trans (g.apply_symm_apply x)
  · intro e
    exact (congrArg g.symm e.symm).trans (g.symm_apply_apply x)

theorem short (s : List (Perm m)) : (compressGenerators s).length ≤ m^2 := by
  simpa only [Nat.card_fin,pow_two] using
    compressGenerators_length (MonoidHom.id (Perm m)) Function.injective_id s

end Calculus

end GI.LogSquared.QuotientChief
end
