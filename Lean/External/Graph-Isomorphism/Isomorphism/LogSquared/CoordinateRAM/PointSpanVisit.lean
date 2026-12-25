module

public import Isomorphism.LogSquared.CoordinateRAM.PointSpanCalls

@[expose] public section

/-! # Enumerate all and only the ordered heavy-product requests -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace SpanJoin

theorem byTail {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] {n : α → ℕ}
    (u : ∀ i, G i →* Perm (n i)) (f : ∀ i, H i →* G i) (t : ∀ i, List (G i))
    (ans : ∀ i, G i → Option (GeneratorCoset (H i))) (hn : Num Γ n)
    (ht : PermList Γ (fun i => (t i).map (u i)))
    (body : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ g : ∀ i, G (e i), (∀ i, g i ∈ t (e i)) →
        Scan.Table Δ (fun i => u (e i) (g i)) →
        Word Δ (fun i => Solvable.reply ((u (e i)).comp (f (e i))) (ans (e i) (g i)))) :
    Reads u f t ans Γ :=
  body (e := Sigma.fst) (Δ := Γ.bindFin fun i => (t i).length) ⟨some,fun _ _ => rfl⟩
    (fun z => (t z.1).get z.2) (fun _ => List.get_mem _ _)
    (Atom.Probe.entries (l := t) (f := fun i => u i) ht hn)

end SpanJoin

namespace PointBoard
variable {x : α → PointBoard}
open GI.LogSquared.Positions.Mixed.Chart GI.Position.Batches
open GI.RAM.First.Affine.Chart GI.RAM.QuarticProjection
open GI.RAM.First.Quartic.LabelScheme GI.RAM.ShortRead
attribute [local instance] pointType ambientEq

open GI.LogSquared.Positions.Mixed
namespace BranchPlan

variable {r : α → ℕ} [∀ i, Fintype (x i).I]
    {d : ∀ i, (x i).BranchPlan (r i)} {l : ∀ i, Reached (d i)}

variable {u : ∀ i, Stored (d i)} (w : ∀ i, ProductWork (u i))

theorem visit (h : Names Γ x) (v : Visible l Γ)
    (t : PermList Γ (fun i => (l i).coreTails.map (l i).batchAct))
    (read : Leaves w l Γ) : ProductWords w l Γ := by
  unfold ProductWords
  apply SpanJoin.byTail _ _ _ _ h.total t
  intro β Δ e inc g mem tables
  have m := (Visible.pull l v inc).offset (h.toLengths.pull inc) g tables
  exact restoreOne (l := fun i => l (e i)) (u := fun i => u (e i))
    (fun i => w (e i)) g (read inc g mem tables m)

theorem readSpan (h : Names Γ x) (p : Num Γ (fun i => rowCap (x i).u (r i)))
    (s : PermList Γ (fun i => (l i).coreInput.map (l i).batchAct))
    (v : Visible l Γ) (read : Leaves w l Γ) :
    Word Γ (fun i => Solvable.reply (l i).batchAct ((l i).spanAnswer (u i))) :=
  fromProducts w h p s (visit w h v (coreScan (l := l) h p s) read)

end BranchPlan
end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
