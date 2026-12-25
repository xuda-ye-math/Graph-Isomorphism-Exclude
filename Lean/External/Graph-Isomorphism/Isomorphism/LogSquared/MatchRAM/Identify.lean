module

public import Isomorphism.LogSquared.MatchRAM.Test

@[expose] public section

/-! # Failure detection and exact first-success recovery -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}
variable {p : ∀ i, (a i).G × (b i).G} {s : ∀ i, List ((a i).G × (b i).G)}

def relations (a b : α → Deck) := fun i => Models.trials (a i).rows (b i).rows

def result (a b : α → Deck) := fun i => Models.identify (a i).rows (b i).rows

variable (w : Ready Γ a) (v : Ready Γ b)
include w v

theorem checks :
    Num (Γ.bindFin (fun i => (relations a b i).length))
      (fun z => bit (Models.test (a z.1).rows (b z.1).rows
        ((relations a b z.1).get z.2) = true)) :=
  test (w.lift _) (v.lift _) (graphs w v).entries

theorem failed :
    Num Γ (fun i => bit (result a b i = none)) :=
  find_none (l := relations a b) (q := fun i => Models.test (a i).rows (b i).rows)
    (graphs w v).count (checks w v)

theorem accepted :
    Num Γ (fun i => bit ((result a b i).isSome = true)) := by
  apply (bit_not (failed w v)).congr
  intro i
  cases result a b i <;> simp

theorem identify (ok : ∀ i, result a b i = some (s i)) :
    Items Γ (fun i => pair (a i) (b i)) s := by
  obtain ⟨j,hj,e⟩ := find_some (l := relations a b)
    (q := fun i => Models.test (a i).rows (b i).rows)
    (graphs w v).count (checks w v) ok
  have h := Archive.Visible.get (l := relations a b)
    (f := fun i => (pair (a i) (b i)).block) (graphs w v) j hj
  exact h.congr fun i => congrArg (pair (a i) (b i)).block (e i)

end GI.LogSquared.Wide.Wire.MatchPlay
end
