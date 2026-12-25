module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkValue
public import GIReduce.LogSquared.Coordinates.ForwardMark
public import GIMachine.First.Scan.Permutations

@[expose] public section

/-! # Read the numbered permutation of a large slot from the mixed action -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models GI.RAM.Quartic GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical

namespace PositionTape
namespace Positions
variable {z : α → Input} (h : Positions Γ z)
    (t : ∀ i j, Atoms.Product ((z i).R.labels j))
    (act : ∀ i, (z i).Row → (z i).Row)
    (forward : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (z (e i)).Row, Spectral.At Δ (fun i => (z (e i)).sites) s →
      Spectral.At Δ (fun i => (z (e i)).sites) (fun i => act (e i) (s i)))

include h forward in
theorem restoredTable (j : ∀ i, (z i).R.Big)
    (hj : Spectral.At Γ (fun i => (z i).slots) (fun i => (j i).val))
    (hn : Num Γ (fun i => (z i).width (j i)))
    (tag : ∀ i x m, (z i).R.letterAt (j i) x = some m →
      (z i).tag (act i (.inr m)) - 1 = ((z i).R.recovered (t i) (j i) x).val) :
    Scan.Table Γ (k := fun i => (z i).width (j i))
      (fun i => (z i).R.recovered (t i) (j i)) := by
  let n := fun i => (z i).width (j i)
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Scan.table hn
  refine (h.pull inc).letterValue (fun r => j r.1) (hj.liftFin n) Sigma.snd (Num.finIndex Γ n)
    (fun r => (z r.1).R.recovered (t r.1) (j r.1) r.2) ?_ ?_
  · exact fun r => (z r.1).R.unmarked (t r.1) (j r.1) r.2
  intro β Δ e a m hm hs
  let f := fun i => (e i).1
  have ac : Inclusion Γ Δ f := ⟨a.port ∘ inc.port,fun k i =>
    (a.value (inc.port k) i).trans (inc.value k (e i))⟩
  obtain ⟨r,hr,er⟩ := forward ac _ hs
  have w := (h.pull ac).get r hr
  apply (w.tag.sub (Num.const _ 1)).congr
  intro i
  rw [er i]
  exact tag (f i) (e i).2 (m i) (hm i)

end Positions

end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
