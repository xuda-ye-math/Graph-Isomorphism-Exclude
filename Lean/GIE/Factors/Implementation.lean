module

public import GIE.Factors.Large

@[expose] public section

/-! # Computing the two kinds of probes on natural letters -/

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

namespace Large

variable {a : ℕ}

theorem visible (f : α → Large a) (w : Ready Γ (Large.q ∘ f)) :
    Num Γ (fun i => (f i).size) ∧ Num Γ (fun i => (f i).v) ∧
    Images (e := Large.q ∘ f) Γ (fun i => (f i).test.a) := by
  let y i := (sectionOf (f i).h)
  let r i := (f i).W
  let d i := (f i).hd
  let t i := (f i).bound
  have v : ∀ i, ¬ (r i).order ≤ (f i).q.scale ^ GI.Simple.sparseExponent a 0 :=
    fun i => (f i).high
  have g := job w.toGiven (fun i => (f i).h)
  have s := selected g
  have m := GI.Quartic.TableRAM.Primitive.Recognition.prepare y r d t v g s w.degree
  have u := m.count
  refine ⟨s.count,u,?_⟩
  exact assemble (e := Large.q ∘ f) (h := fun i => (f i).h) (u := fun i => (f i).v)
    (f := fun i => (f i).rule) w.toGiven u (readable_letters y r d t v m)
    (fun i => (f i).action) (fun i => (f i).realizes_letters)

theorem presented : Presented (Large.q (a := a)) Large.test := by
  intro α Γ f w
  obtain ⟨n,l,r⟩ := visible f w
  exact ⟨n.mul l,r⟩

theorem search : Trials (Large.q (a := a)) Large.trials := by
  intro α Γ f w
  obtain ⟨n,l,r⟩ := visible f w
  refine ⟨n,?_⟩
  intro j h
  exact ⟨n.mul l,l,n.mul (Cap.fixed_power w.budget 14),r,order_word (j := j) l h⟩

theorem solve (a : ℕ) : Solves (Large.q (a := a)) := by
  apply Trials.run (s := Large.trials) search
  let p := @Subtype.val (Large a) (fun x => ¬ hit x.trials)
  have v : Presented (Large.q ∘ p) (fun i => (p i).test) := by
    intro α Γ g w
    exact presented (a := a) (p ∘ g) w
  exact Presented.finish (p := Large.q ∘ p) (d := fun i => (p i).test) v
    (fun i g => i.val.complete g i.property)

end Large

end GIE.Descent.Gap
