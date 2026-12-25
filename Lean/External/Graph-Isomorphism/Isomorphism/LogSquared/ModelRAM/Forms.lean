module

public import Isomorphism.LogSquared.ModelRAM.Polar

@[expose] public section

/-! # Visible form candidates and type markers -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.LabelScheme (bit_forall bit_exists)
variable {u : α → Format} {m : α → ℕ}
    {v w : ∀ i, Fin (m i) → (u i).K}
    {A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K}

theorem Space.forms (s : Space Γ u m) :
    Archive.Visible Γ (fun i => (u i).matrix)
      (fun i => formCandidates (u i).table.rows (m i)) := by
  let n := fun i => (arrays (u i).table.rows (m i)).length
  have a : Grid (Γ.bindFin n) (fun z => u z.1) (fun z => m z.1)
      (fun z => (arrays (u z.1).table.rows (m z.1)).get z.2) := s.matrices.entries
  exact s.matrices.filter (fun i => Models.polarTest (u i).table.rows) (a.polar (s.lift n))

def Format.marker (b : Format) {k : ℕ} : Tag b.K k → Bits
  | .sl => [false,false]
  | .sp => [false,true]
  | .su => [true,false]
  | .quad A => true :: true :: b.matrix A

theorem Space.quads (s : Space Γ u m) :
    Archive.Visible Γ (fun i => (u i).marker)
      (fun i => (formCandidates (u i).table.rows (m i)).map Tag.quad) := by
  apply Archive.map (fun i => formCandidates (u i).table.rows (m i))
    (fun _ => Tag.quad) s.forms.count
  exact (Word.const _ [true,true]).append s.forms.entries

end GI.LogSquared.Wide.Wire.ModelPlay
end
