module

public import Isomorphism.LogSquared.MatchRAM.Graphs

@[expose] public section

/-! # First-hit lookup on trial relations, including failed graphs -/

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

theorem Ready.one (w : Ready Γ a) : Mark Γ a (fun _ => 1) := by
  apply Word.congr (Scan.Table.identity w.size)
  intro i
  simp only [map_one]

set_option maxHeartbeats 600000 in
theorem lookup (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) (h : Mark Γ a x) :
    Mark Γ b (fun i => Models.read (s i) (x i)) := by
  let n := fun i => (s i).length
  let q := fun i (z : (a i).G × (b i).G) => decide (z.1 = x i)
  let g := fun i => ((s i).find? (q i)).getD (1,1)
  have d := paired w v
  have e := left (Γ := Γ.bindFin n) (a := fun z => a z.1) (b := fun z => b z.1)
    (p := fun z => (s z.1).get z.2) (w.lift n) (r.entries d)
  have t := e.eq (h.lift n) (w.lift n)
  have f : Mark Γ (fun i => pair (a i) (b i)) g :=
    first_value (r.visible d) q (fun _ => (1,1)) d.one
      (t.congr fun _ => congrArg bit (propext decide_eq_true_iff).symm)
  apply Word.congr (right (p := g) w v f)
  intro i
  simp only [g,Models.read,q]
  cases (s i).find? (fun z => decide (z.1 = x i)) <;> rfl

theorem swap (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) :
    Items Γ (fun i => pair (b i) (a i)) (fun i => (s i).map Prod.swap) := by
  let n := fun i => (s i).length
  have g := r.entries (paired w v)
  let f := fun z : Σ i, Fin (n i) => (s z.1).get z.2
  have e := pair_mark (v.lift n) (w.lift n) (p := fun z => (f z).swap)
    (right (p := f) (w.lift n) (v.lift n) g) (left (p := f) (w.lift n) g)
  apply items
  exact Archive.map s (fun _ => Prod.swap) r.count e

end GI.LogSquared.Wide.Wire.MatchPlay
end
