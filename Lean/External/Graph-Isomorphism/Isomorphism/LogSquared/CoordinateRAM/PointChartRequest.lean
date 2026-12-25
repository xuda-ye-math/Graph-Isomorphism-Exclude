module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixOrder

@[expose] public section

/-! # Vector addition, scalar lines and matrix images in a local chart -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

inductive Question
  | act | dual | add | span

def actionTest {F I : Type} [Field F] [Fintype I] (A : Matrix I I F) (v w y : I → F) :
    Question → Prop
  | .act => ∀ k, (∑ j, A k j * v j) = w k
  | .dual => ∀ k, (∑ j, A j k * v j) = w k
  | .add => v + w = y
  | .span => ∃ c : F, c • v = w

variable {v w y : ∀ i, Fin (m i) → (u i).K}

theorem Line.smul (a : Line Γ u m v) (s : Space Γ u m) {c : ∀ i, (u i).K}
    (b : Scalar Γ u c) : Line Γ u m (fun i => c i • v i) :=
  line s.dim ((b.lift m).mul a.entries (s.field.lift m))

theorem Line.span (a : Line Γ u m v) (b : Line Γ u m w) (s : Space Γ u m) :
    Num Γ (fun i => bit (∃ c : (u i).K, c • v i = w i)) := by
  let l := fun i => (u i).table.rows.length
  have h := ((a.lift l).smul (s.lift l) (c := fun z => (u z.1).table.rows.get z.2)
    s.field.table.entries).eq (b.lift l) (s.lift l)
  apply (bit_exists (q := fun i j => (u i).table.rows.get j • v i = w i)
    s.field.table.count h).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨_,hj⟩
  rintro ⟨c,hc⟩
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((u i).table.all c)
  exact ⟨j,by rwa [hj]⟩

theorem Grid.actionTest (s : Space Γ u m)
    {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (u i).K} (g : Grid Γ u m A)
    (a : Line Γ u m v) (b : Line Γ u m w) (c : Line Γ u m y) (q : Question) :
    Num Γ (fun i => bit (ModelPlay.actionTest (A i) (v i) (w i) (y i) q)) := by
  cases q with
  | act => exact ((g.mulVec a s).eq b s).congr fun _ => congrArg bit (propext funext_iff)
  | dual => exact (((g.transpose s).mulVec a s).eq b s).congr fun _ => congrArg bit (propext funext_iff)
  | add => exact (a.add b s).eq c s
  | span => exact a.span b s

end GI.LogSquared.Wide.Wire.ModelPlay
end
