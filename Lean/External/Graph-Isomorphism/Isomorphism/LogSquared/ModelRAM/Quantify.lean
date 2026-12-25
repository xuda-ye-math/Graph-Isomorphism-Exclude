module

public import Isomorphism.LogSquared.ModelRAM.Values

@[expose] public section

/-! # Quantifying over all coordinates of an extension field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_eq_num bit_forall bit_exists)
open GI.RAM.Quartic.Affine.Radical (vector_word vector_at)

variable {u : α → Format} {x y c : ∀ i, (u i).V}

def arity (u : α → Format) := fun i => (u i).rows.length

abbrev Input (u : α → Format) := Σ i, Fin (arity u i)

def entry (u : α → Format) (z : Input u) : (u z.1).V := (u z.1).rows.get z.2

theorem Supply.next (s : Supply Γ u) :
    Supply (Γ.bindFin (arity u)) (fun z => u z.1) := s.lift _

theorem Supply.here (s : Supply Γ u) :
    Value (Γ.bindFin (arity u)) (fun z => u z.1) (entry u) := s.rows.entries

theorem Value.up (hx : Value Γ u x) :
    Value (Γ.bindFin (arity u)) (fun z => u z.1) (fun z => x z.1) := hx.lift _

theorem Supply.all (s : Supply Γ u) {P : ∀ i, (u i).V → Prop}
    (t : Num (Γ.bindFin (arity u)) (fun z => bit (P z.1 (entry u z)))) :
    Num Γ (fun i => bit (∀ x, P i x)) := by
  apply (bit_forall s.rows.count (q := fun i j => P i ((u i).rows.get j)) t).congr
  intro i
  apply congrArg bit
  apply propext
  refine ⟨fun h v => ?_,fun h j => h _⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (PowerCode.words_all v)
  exact h j

theorem Supply.any (s : Supply Γ u) {P : ∀ i, (u i).V → Prop}
    (t : Num (Γ.bindFin (arity u)) (fun z => bit (P z.1 (entry u z)))) :
    Num Γ (fun i => bit (∃ x, P i x)) := by
  apply (bit_not (s.all (P := fun i v => ¬ P i v) (bit_not t))).congr
  intro i
  simp only [not_forall,not_not]

end GI.LogSquared.Wide.Wire.ModelPlay
end
