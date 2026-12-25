module

public import Isomorphism.LogSquared.DisplacementRAM.Probe

@[expose] public section

/-! # The first compatible representative and the exact Schreier list -/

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

variable (c : ∀ i, GeneratorCoset (u i).N.G)
    (hc : Word Γ (fun i => Solvable.reply (u i).act (some (c i))))
include hc



theorem pick :
    Word Γ (fun i => Solvable.reply (u i).act
      (GI.LogSquared.Wide.Equations.select ((u i).rows main).action (a i) (b i) (c i))) := by
  obtain ⟨hs,hg⟩ := Solvable.parts (fun i => (u i).act) (fun i => some (c i)) h.seed.degree hc
  let l := fun i => Sift.orbitReps ((u i).rows main).action (a i) (c i).generators
  let q := fun i (g : (u i).N.G) =>
    decide (((u i).rows main).action.act (a i) (g * (c i).rep) = b i)
  obtain ⟨hl,hr⟩ := h.transversal main a ha (fun i => (c i).generators) hs
  have hk := Atom.Probe.count (l := l) (f := fun i => (u i).act) hl
  have ht := h.test main a ha b hb l (fun i => (c i).rep) hl hg
  let P := fun i => (l i).find? (q i) = none
  unfold GI.LogSquared.Wide.Equations.select
  apply cases_word (P := P) (find_none (l := l) (q := q) hk ht)
  · apply (Word.bit _ false).congr
    intro z
    rw [show (l z.val).find? (q z.val) = none from z.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  choose y hy using fun z : {i // ¬P i} =>
    Option.ne_none_iff_exists'.mp (show (l (e z)).find? (q (e z)) ≠ none from z.property)
  have ht' := ht.pull (Δ := (Γ.reindex e).bindFin fun z => (l (e z)).length)
    (fun z => ⟨e z.1,z.2⟩) id (by rintro (_|_) _ <;> rfl)
  obtain ⟨j,hj,eq⟩ := find_some (l := fun z => l (e z)) (q := fun z => q (e z))
    (hk.reindex e) ht' hy
  have hm := h.seed.degree.reindex e
  have hv := Atom.Probe.get (l := fun z => l (e z)) (f := fun z => (u (e z)).act)
    (hl.reindex e) hm (i := j) hj
  apply ((Word.bit _ true).append (Word.append (hr.reindex e) (hv.mul (hg.reindex e) hm))).congr
  intro z
  rw [hy z]
  dsimp only
  rw [eq z,← map_mul]
  rfl

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
