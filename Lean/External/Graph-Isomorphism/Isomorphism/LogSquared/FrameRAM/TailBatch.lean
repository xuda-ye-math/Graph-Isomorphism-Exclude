module

public import Isomorphism.LogSquared.FrameRAM.TailObserve
public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreEach

@[expose] public section

/-! # Gather generator images and offsets with the original multiplicities -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.FiniteAlgebra GI.FiniteAlgebra.Dispatch
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.Faithful.Ordinary.Matching GI.Auxiliary.SingleExponential.Central.Encoding
open GI.RAM.Quartic.Elimination GI.RAM.QuarticProjection
namespace Tail
variable {α : Type} {Γ : Formula.Context α} {n m : α → ℕ}
    {S : α → Type} [∀ i, Group (S i)] {u : ∀ i, S i →* Perm (n i)}
    {ψ : ∀ i, S i →* Perm (m i)}

open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard.Correction

theorem gather {F : α → Solvable.Frame} (hn : Num Γ (fun i => (F i).n))
    (hl : PermList Γ (fun i => (F i).N.gens.map (F i).act))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ x : ∀ i, (F (e i)).N.G, Scan.Table Δ (fun i => (F (e i)).act (x i)) →
        Word Δ (fun i => (F (e i)).rows ((F (e i)).images (x i)))) :
    Word Γ (fun i => (F i).matrices) := by
  have count := Atom.Probe.count (l := fun i => (F i).N.gens)
    (f := fun i => ⇑(F i).act) hl
  have ha := feed (fun i => ⇑(F i).act) (fun i => (F i).N.gens)
    (fun i g => (F i).rows ((F i).images g)) hn hl (fun e inc x _ => one e inc x)
  have ht := Restrict.flatMap_word (l := fun i => (F i).N.gens)
    (f := fun i g => (F i).rows ((F i).images g)) count ha
  apply (count.put.append ht).congr
  intro i
  let f := fun a => ((F i).images a).map (F i).values
  change _ = Codec.nat.put ((F i).N.gens.map f).length ++
    ((F i).N.gens.map f).flatMap Codec.nat.list.list.put
  rw [List.length_map,List.flatMap_map]
  rfl

theorem offsets {q : α → Solvable.Job} (hn : Num Γ (fun i => (q i).n))
    (hl : PermList Γ (fun i => (q i).N.gens.map (q i).act))
    (one : ∀ {β : Type} {Δ : Formula.Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ x : ∀ i, (q (e i)).N.G, Scan.Table Δ (fun i => (q (e i)).act (x i)) →
        Word Δ (fun i => (q (e i)).row ((q (e i)).x.f (x i)))) :
    Word Γ (fun i => (q i).rows ((q i).N.gens.map (q i).x.f)) :=
  map_rows (p := fun i => (q i).p) (V := fun i => (q i).N.V)
    (cs := fun i => (q i).N.coords.tests) (l := fun i => (q i).N.gens) (fun i => (q i).x.f)
    (Atom.Probe.count (f := fun i => ⇑(q i).act) (l := fun i => (q i).N.gens) hl)
    (feed (fun i => ⇑(q i).act) (fun i => (q i).N.gens)
      (fun i g => (q i).row ((q i).x.f g)) hn hl (fun e inc x _ => one e inc x))

end Tail

end GI.LogSquared.FrameRAM.ListedPair
end
