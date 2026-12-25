module

public import Isomorphism.LogSquared.MatchRAM.Pair

@[expose] public section

/-! # Reading either side of a product-group table -/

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

theorem left (w : Ready Γ a) (h : Mark Γ (fun i => pair (a i) (b i)) p) :
    Mark Γ a (fun i => (p i).1) :=
  Atom.Pointwise.left_table (m := fun i => (b i).n)
    (w := fun i => join (a i) (b i) (p i)) w.size h (fun _ => First.Lift.left _)

theorem right (w : Ready Γ a) (v : Ready Γ b) (h : Mark Γ (fun i => pair (a i) (b i)) p) :
    Mark Γ b (fun i => (p i).2) := by
  have g : Scan.Table Γ (fun i => join (a i) (b i) (p i)) := h
  let k := fun i => (b i).n
  have j := Num.finIndex Γ k
  have size := w.size.liftFin k
  have e := (g.liftFin k).apply (j := fun z => Fin.natAdd (a z.1).n z.2) (size.add j)
  apply Scan.table v.size
  apply (e.sub size).congr
  intro z
  simp only [join,MonoidHom.comp_apply,First.Lift.right,Fin.val_natAdd,Nat.add_sub_cancel_left]
  rfl

theorem paired (w : Ready Γ a) (v : Ready Γ b) :
    Ready Γ (fun i => pair (a i) (b i)) := by
  refine ⟨w.size.add v.size,?_⟩
  let m := fun i => (a i).rows.length
  let n := fun z : Σ i, Fin (m i) => (b z.1).rows.length
  have t := pair_mark (w := (w.lift m).lift n) (v := (v.lift m).lift n)
    (p := fun z => ((a z.1.1).rows.get z.1.2,(b z.1.1).rows.get z.2))
    ((w.rows.entries w).lift n) ((v.rows.lift m).entries (v.lift m))
  apply items
  apply Archive.Visible.congr (Archive.product (fun i => (a i).rows) (fun i => (b i).rows)
    (f := fun i => (pair (a i) (b i)).mark) (fun _ => id) w.rows.count v.rows.count t)
  exact fun _ => List.map_id _

end GI.LogSquared.Wide.Wire.MatchPlay
end
