module

public import GIMachine.Quartic.Affine.Nonunit.Commutator

@[expose] public section

/-!
# Centralizer coordinates by homogeneous elimination

The first elimination computes the commutation kernel. The second
selects its ordered basis using the original algebra coordinates.
-/

noncomputable section

namespace GI.RAM.Quartic.Nonunit

open Module GI.FiniteAlgebra Formula Elimination

theorem central_images {p n t : ℕ} [Fact p.Prime] {A : Type} [Ring A]
    [Algebra (ZMod p) A] (b : Basis (Fin n) (ZMod p) A) (g : Fin t → A) :
    (Coordinates.fromBasis (centralBasis b g)).gens.map
      (Subalgebra.centralizer (ZMod p) (Set.range g)).val = centralRows b g := by
  simp only [Coordinates.fromBasis,List.map_map,Function.comp_def,Subalgebra.coe_val,
    centralBasis_apply,List.map_get_finRange]

namespace Visible

variable {α : Type} {Γ : Context α} {p n t : α → ℕ} [∀ a, Fact (p a).Prime]
    {A : α → Type} [∀ a, Ring (A a)] [∀ a, Algebra (ZMod (p a)) (A a)]
    {b : ∀ a, Basis (Fin (n a)) (ZMod (p a)) (A a)}
    (h : Visible Γ b) (g : ∀ a, Fin (t a) → A a)
    (hg : Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      ((List.finRange (t a)).map (g a))))
include h hg

set_option maxHeartbeats 500000 in
theorem centralRows :
    Word Γ (fun a => rows (Coordinates.fromBasis (b a)).tests
      (GI.FiniteAlgebra.centralRows (b a) (g a))) := by
  let d := fun a => Coordinates.fromBasis (b a)
  let cs := fun a => checks (b a) (g a)
  let ds := fun a => (d a).tests
  let xs := fun a => (d a).gens
  let k := fun a => (xs a).length
  have ht : Num Γ t := (count hg).congr fun _ => by rw [List.length_map,List.length_finRange]
  have hc : Num Γ (fun a => (cs a).length) := (ht.mul h.size).congr fun _ => by
    simp only [cs,checks,List.length_map,List.length_product,List.length_finRange]
  have hx : Word Γ (fun a => rows (cs a) (xs a)) := by
    have hv := all_rows (xs := xs) (cs := ds) h.width h.basis
    have hw := (h.liftFin k).commutators (t := fun z => t z.1)
      (fun z => g z.1) (hg.liftFin k) (fun z => (xs z.1).get z.2) hv
    have hm := map_rows (I := A) (l := xs) (cs := cs) (fun _ => id) h.height hw
    exact hm.congr fun _ => by rw [List.map_id]
  have hk := kernel_with cs ds xs h.prime hc h.width hx h.basis
  apply (Elimination.echelon ds _ h.prime h.width hk).congr
  intro a
  dsimp only [cs]
  rw [tests_checks]
  rfl

theorem centralBasis :
    Visible Γ (fun a => GI.FiniteAlgebra.centralBasis (b a) (g a)) := by
  have hw := h.centralRows g hg
  exact h.restrict (fun a => (Subalgebra.centralizer (ZMod (p a)) (Set.range (g a))).val)
    (fun a => GI.FiniteAlgebra.centralBasis (b a) (g a))
    (fun _ _ _ => Subtype.ext) (count hw)
    (hw.congr fun a => congrArg (rows (Coordinates.fromBasis (b a)).tests)
      (central_images (b a) (g a)).symm)

end Visible
end GI.RAM.Quartic.Nonunit
