module

public import Isomorphism.LogSquared.CoordinateRAM.PointCutRow

@[expose] public section

/-! # Search an ordered list of permutation images with a uniform test -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

section
variable {G : α → Type} [∀ i, Group (G i)] {m : α → ℕ}
  (f : ∀ i, G i →* Perm (m i)) (l : ∀ i, List (G i)) (q : ∀ i, G i → Bool)
  (hm : Num Γ m) (hl : PermList Γ (fun i => (l i).map (f i)))
  (test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ g : ∀ i, G (e i), Scan.Table Δ (fun i => f (e i) (g i)) →
      Num Δ (fun i => bit (q (e i) (g i) = true)))

include hm hl test in
theorem lookupRows :
    Num Γ (fun i => bit ((l i).find? (q i) = none)) ∧
    ∀ g : ∀ i, G i, (∀ i, (l i).find? (q i) = some (g i)) →
      Scan.Table Γ (fun i => f i (g i)) := by
  have n := Atom.Probe.count (l := l) (f := fun i => ⇑(f i)) hl
  have inc : Inclusion Γ (Γ.bindFin fun i => (l i).length) Sigma.fst :=
    ⟨some,fun _ _ => rfl⟩
  have bits := test inc (fun z => (l z.1).get z.2)
    (Atom.Probe.entries (l := l) (f := fun i => ⇑(f i)) hl hm)
  refine ⟨find_none (l := l) (q := q) n bits,?_⟩
  intro g hg
  obtain ⟨k,hk,eq⟩ := find_some (l := l) (q := q) n bits hg
  have w := Atom.Probe.get (l := l) (f := fun i => ⇑(f i)) hl hm (i := k) hk
  exact Word.congr w fun i => congrArg (fun v => (Codec.permutation _).put (f i v)) (eq i)
end

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
