module

public import Isomorphism.LogSquared.CoordinateRAM.CorrectionVisible
public import GIMachine.Quartic.Affine.Scalars.Space

@[expose] public section

/-!
# Restoring from observations in the quotient itself

If the coordinate module has an effective prime-field presentation,
the identity reading suffices. The scalar map sends c to c times the
left vector, so its images on a field basis are observable even for
the zero vector.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.First.Quartic.Inflation.Affine.Correction

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra

def Task.direct (z : Task) [Module (ZMod z.p) z.V] [IsScalarTower (ZMod z.p) z.F z.V]
    (b : Coordinates (ZMod z.p) z.V) : z.Reading where
  U := z.V
  coords := b
  read := id
  injective := Function.injective_id
  line := ((LinearMap.id (R := z.F) (M := z.F)).smulRight z.left).restrictScalars (ZMod z.p)
  apply _ := rfl

theorem directVisible {α : Type} {Γ : Context α} (z : α → Task)
    [∀ i, Module (ZMod (z i).p) (z i).V] [∀ i, IsScalarTower (ZMod (z i).p) (z i).F (z i).V]
    (b : ∀ i, Coordinates (ZMod (z i).p) (z i).V)
    (degree : Num Γ (fun i => (z i).m))
    (space : ScalarSpace Γ (fun i => (z i).B) b)
    (left : Word Γ (fun i => Elimination.row (b i).tests (z i).left))
    (observe : ∀ {β : Type} {Δ : Context β} (e : β → α) (a : Γ.Key → Δ.Key),
      (∀ k i, Δ.val (a k) i = Γ.val k (e i)) →
      ∀ g : ∀ i, (z (e i)).H, Scan.Table Δ (fun i => (z (e i)).act (g i)) →
        Word Δ (fun i => Elimination.row (b (e i)).tests
          ((z (e i)).ρ.act (g i) (z (e i)).left)) ∧
        Word Δ (fun i => Elimination.row (b (e i)).tests
          ((z (e i)).ρ.act (g i) (z (e i)).right))) :
    Visible Γ z (fun i => (z i).direct (b i)) :=
  ⟨degree,space.field,space.width,space.line (v := fun i => (z i).left) left,observe⟩

end GI.RAM.First.Quartic.Inflation.Affine.Correction
