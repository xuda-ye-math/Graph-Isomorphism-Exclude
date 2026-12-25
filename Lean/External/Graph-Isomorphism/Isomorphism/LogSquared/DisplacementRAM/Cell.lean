module

public import Isomorphism.LogSquared.DisplacementRAM.Align
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Intersection

@[expose] public section

/-! # Encoding a compressed cell of the marked comparison -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha


variable (b : ∀ i, ((u i).orbit main).Index) (hb : Num Γ (fun i => (b i).val))
include hb

open GI.LogSquared.Wide
variable {q : α → ℕ} (T : ∀ i, Numbered (q i) (u i).m (u i).N.G)
    (ht : ∀ i, (T i).action = (u i).act)
    (hs : ∀ i, (T i).gens = (u i).N.gens)

variable (L : ∀ i, ((u i).orbit main).Index → ((u i).orbit main).Index → (u i).N.Raw)

include ht

theorem cell (hr : Word Γ (fun i => Solvable.reply (u i).act (L i (a i) (b i)))) :
    Word Γ (fun i => Solvable.reply (T i).action
      (Equations.matrix ((u i).rows main) (T i) (L i) (a i) (b i))) := by
  apply GI.Quartic.TableRAM.shrinkWord T
    (fun i => Equations.aligned ((u i).rows main) (L i) (a i) (b i)) h.seed.degree
  apply (h.align main a ha b hb (fun i => L i (a i) (b i)) hr).congr
  intro i
  rw [ht i]
  rfl

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
