module

public import Isomorphism.LogSquared.MatchRAM.Lookup

@[expose] public section

/-! # Testing reverse lookup and multiplicativity on every row -/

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

def size (a : α → Deck) := fun i => (a i).rows.length

abbrev AtRow (a : α → Deck) := Σ i, Fin (size a i)

def row (a : α → Deck) (z : AtRow a) := (a z.1).rows.get z.2

theorem Ready.row (w : Ready Γ a) :
    Mark (Γ.bindFin (MatchPlay.size a)) (fun z => a z.1) (MatchPlay.row a) :=
  w.rows.entries w

theorem Ready.all (w : Ready Γ a) {P : ∀ i, (a i).G → Prop}
    (h : Num (Γ.bindFin (MatchPlay.size a)) (fun z => bit (P z.1 (MatchPlay.row a z)))) :
    Num Γ (fun i => bit (∀ x, P i x)) := by
  apply (First.Quartic.LabelScheme.bit_forall w.rows.count
    (q := fun i j => P i ((a i).rows.get j)) h).congr
  intro i
  apply congrArg bit
  apply propext
  refine ⟨fun h x => ?_,fun h _ => h _⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((a i).all x)
  exact h j

theorem forward (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) :
    Num Γ (fun i => bit (∀ x, Models.back (s i) (Models.read (s i) x) = x)) := by
  apply w.all
  let n := size a
  have f := lookup (w.lift n) (v.lift n) (r.lift n) w.row
  have g := lookup (v.lift n) (w.lift n) ((swap w v r).lift n) f
  exact g.eq w.row (w.lift n)

theorem reverse (w : Ready Γ a) (v : Ready Γ b)
    (r : Items Γ (fun i => pair (a i) (b i)) s) :
    Num Γ (fun i => bit (∀ y, Models.read (s i) (Models.back (s i) y) = y)) := by
  apply v.all
  let n := size b
  have f := lookup (v.lift n) (w.lift n) ((swap w v r).lift n) v.row
  have g := lookup (w.lift n) (v.lift n) (r.lift n) f
  exact g.eq v.row (v.lift n)

end GI.LogSquared.Wide.Wire.MatchPlay
end
