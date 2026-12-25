module

public import GIE.Orbits.Pairs

@[expose] public section

/-! # Generating all pair probes on a presented action -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Records (Weighted)
open GI.LogSquared GI.LogSquared.QuotientChief
variable {e : α → Gap}
open GI.RAM.First.Affine.Chart
open GIE.Tuples (Tuple rename)
variable {u : α → ℕ}

theorem ordered_word {x y : ∀ i, Fin (u i)} (a : Num Γ (fun i => (x i).val))
    (b : Num Γ (fun i => (y i).val)) :
    Word Γ (fun i => Tuples.arg (ordered (x i) (y i))) :=
  ((Num.const Γ 2).put.append ((a.put.length.put.append a.put).append
    (b.put.length.put.append b.put))).congr fun i => by
    simp [Tuples.arg,Tuples.letter,ordered,records,GI.RAM.First.Labels.frame]

variable {ι : Type} {p : ι → Gap} {d : ∀ i, Detector (p i)}

def Presented (p : ι → Gap) (d : ∀ i, Detector (p i)) :=
  ∀ {α : Type} {Γ : Context α} (f : α → ι), Ready Γ (p ∘ f) →
    Num Γ (fun i => (d (f i)).u) ∧ Images (e := p ∘ f) Γ (fun i => (d (f i)).a)

theorem Presented.pull (h : Presented p d) {β : Type} (f : β → ι) :
    Presented (p ∘ f) (fun i => d (f i)) :=
  fun g w => h (f ∘ g) w

theorem Presented.pairs (h : Presented p d) : Trials p (fun i => (d i).pairs) := by
  intro α Γ f w
  obtain ⟨v,a⟩ := h f w
  refine ⟨v.mul v,?_⟩
  intro j m
  obtain ⟨x,y⟩ := digits (j := j) v m
  exact ⟨v,.const _ 2,v.mul v,a,ordered_word (x := fun i => (j i).divNat)
    (y := fun i => (j i).modNat) x y⟩

theorem Presented.finish (h : Presented p d) (g : ∀ i, (d i).agrees → (p i).split) :
    Solves p :=
  Trials.run (s := fun i => (d i).pairs) (Presented.pairs h) (by_split (fun i => d i.val)
    (fun i => g _ ((d i.val).matched i.property)) (h.pull Subtype.val))

end GIE.Descent.Gap
