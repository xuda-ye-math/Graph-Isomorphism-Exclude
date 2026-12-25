module

public import Isomorphism.LogSquared.PerfectRAM.Representative
public import Isomorphism.LogSquared.PerfectRAM.Large

@[expose] public section

/-! # A visible preimage of the prescribed short marker in both size ranges -/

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


open GI.LogSquared.Affine (Marker listed large select)
open GI.Vector.Affine.Job

namespace Source
variable (u : Source) (j : u.w.Row) (main : GI.CFSG)

abbrev short := u.w.order (u.label j) ≤ Seed.cap u.d GI.LogSquared.Chief.tablePower
abbrev marker := select u.w (u.label j) main

theorem when_small (hs : u.short j) :
    u.marker j main = listed u.w (u.label j) main := dite_eq_left hs

theorem when_large (hs : ¬ u.short j) (hc : u.w.Large (u.label j)) :
    u.marker j main = large u.w (u.label j) main hc := dite_eq_right hs

end Source

open GI.Vector.Affine.Job GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.ShortRead

namespace Fields
variable {u : α → Source} (h : Fields Γ u)
    (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
variable (hp : Num Γ (fun i => (Scales.mk (u i).d).P))

include h hj hp

theorem marker (main : GI.CFSG) (hd : Num Γ (fun i => (u i).d)) :
    ∃ t : ∀ i, (u i).lift (j i),
      Scan.Table Γ (fun i => (u i).act (t i).val) ∧
      ∀ i, (u i).projection (j i) (t i) = ((u i).marker (j i) main).element := by
  let P := fun i => (u i).short (j i)
  let a := @Subtype.val α P
  let b := @Subtype.val α (fun i => ¬ P i)
  obtain ⟨t,ht,good⟩ := (h.pull (Δ := Γ.reindex a) a id (fun _ _ => rfl)).small_lift
    (fun i => j (a i)) (hj.reindex a) (hp.reindex a) (fun i => i.property) main
  let big := fun i : {i // ¬ P i} =>
    (u (b i)).w.large_order ((u (b i)).label (j (b i))) main.aut (lt_of_not_ge i.property)
  have raw := (h.pull (Δ := Γ.reindex b) b id (fun _ _ => rfl)).large_hit
    (fun i => j (b i)) (hj.reindex b) main (hd.reindex b) big
  let pick := fun i => if hi : P i then t ⟨i,hi⟩ else ((u i).marker (j i) main).lift
  refine ⟨pick,?_,?_⟩
  · apply cases_word (P := P) (h.small_test j hj hp)
    · apply Word.congr ht
      intro i
      dsimp only [pick]
      rw [dite_eq_left i.property]
    · apply Word.congr raw
      intro i
      dsimp only [pick]
      rw [dite_eq_right i.property,Source.when_large _ _ _ i.property (big i)]
  · intro i
    by_cases hi : P i
    · rw [show pick i = t ⟨i,hi⟩ from dite_eq_left hi,Source.when_small _ _ _ hi]
      exact good ⟨i,hi⟩
    · dsimp only [pick]
      rw [dite_eq_right hi]

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
