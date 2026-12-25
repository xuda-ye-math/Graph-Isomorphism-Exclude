module

public import GIE.Factors.Implementation
public import GITheory.FPT.Estimates

@[expose] public section

/-! # Strict certificates for every nonabelian supplemented section -/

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
open GI.Tables GI.Tables.Fixed.Joint GI.Tables.Label GI.Tables.Label.Columns
open GI.RAM.First.Direct.Coordinate

open scoped Classical

variable {ι κ : Type} {p : ι → Gap}

theorem Solves.pull (h : Solves p) (f : κ → ι) : Solves (p ∘ f) := by
  obtain ⟨s,t⟩ := h
  exact ⟨fun i => s (f i),fun g w => t (f ∘ g) w⟩

theorem branch (z : ι → Prop)
    (t : ∀ {α : Type} {Γ : Context α} (f : α → ι), Ready Γ (p ∘ f) → Truth Γ (z ∘ f))
    (u : Solves (fun i : Subtype z => p i.val))
    (v : Solves (fun i : {i // ¬ z i} => p i.val)) : Solves p := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  let f (i : ι) : Certificate (p i) := if h : z i then a ⟨i,h⟩ else c ⟨i,h⟩
  refine ⟨f,?_⟩
  intro α Γ g w
  apply cases_word (t g (unpack w))
  · let x := @Subtype.val α (z ∘ g)
    apply (b (fun i => ⟨g (x i),i.property⟩) (w.reindex x)).congr
    intro i
    simp only [f,x,dite_eq_left (show z (g i.val) from i.property)]
  · let x := @Subtype.val α (fun i => ¬(z ∘ g) i)
    apply (d (fun i => ⟨g (x i),i.property⟩) (w.reindex x)).congr
    intro i
    simp only [f,x,dite_eq_right (show ¬ z (g i.val) from i.property)]

theorem product_plan {a : ℕ} (ord : ∀ d, GI.Simple.ExceptionalOrder.{0} d a) :
    Plan (fun q => ¬q.comm) := by
  let p := @Subtype.val Gap (fun q => ¬q.comm)
  let z (i : {q : Gap // ¬q.comm}) := below i.property a
  change Solves p
  apply branch z
  · intro α Γ f w
    exact check_order (fun i => (f i).property) w a
  · exact small_case (a := a) (fun i : Subtype z => p i.val) (fun i => i.val.property) (fun i => i.property)
  · let g (i : {i // ¬ z i}) : Large a := ⟨p i.val,i.val.property,ord _,i.property⟩
    exact (Large.solve a).pull g

theorem nonabelian_plan (classification : GI.CFSG) : Plan (fun q => ¬q.comm) :=
  product_plan (a := max 17408 ((2 * GI.CFSG.rootExponent) ^ 2))
    (fun _ => classification.aut.order)

end GIE.Descent.Gap
