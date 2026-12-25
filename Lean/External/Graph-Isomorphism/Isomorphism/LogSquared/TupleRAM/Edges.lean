module

public import Isomorphism.LogSquared.TupleRAM.Image

@[expose] public section

/-! # Reading the actual projected edges from the two columns -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay ModelPlay Star.Residual CosetPlay
variable {a : α → Deck} {φ : ∀ i, (q i).d.G →* (a i).G}

variable (w : Mapped Γ q a φ) {j : ∀ i, Fin ((q i).chosen.length+1)}

section
variable (p : Quest) (b : Deck) (f : p.d.G →* b.G)

def destination : Star.Listing b.G := ⟨b.rows,b.all⟩

def edge := slot p.A f p.τ p.i p.σ p.chosen
def positions := kept (destination b) p.A f p.τ p.i p.σ p.chosen

theorem low_eq (k : Fin (p.chosen.length+1)) :
    (edge p b f k).low.group = (lower p k).map f := by
  cases k using Fin.cases <;> rfl

theorem high_eq (k : Fin (p.chosen.length+1)) :
    (edge p b f k).high.group = (upper p k).map f := by
  cases k using Fin.cases <;> rfl

end

variable {y : ∀ i, (a i).G} (hj : Num Γ (fun i => (j i).val)) (h : Mark Γ a y)
include w hj h

theorem low :
    Num Γ (fun i => bit (y i ∈ (edge (q i) (a i) (φ i) (j i)).low.group)) :=
  (w.mem (w.tests.low j hj) h).congr fun i => by rw [low_eq]

theorem high :
    Num Γ (fun i => bit (y i ∈ (edge (q i) (a i) (φ i) (j i)).high.group)) :=
  (w.mem (w.tests.high j hj) h).congr fun i => by rw [high_eq]

end GI.LogSquared.Wide.Wire.TuplePlay
end
