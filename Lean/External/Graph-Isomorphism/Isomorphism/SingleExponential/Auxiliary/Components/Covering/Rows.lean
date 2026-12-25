module

public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Action

@[expose] public section

/-!
# Computing all incidences on an explicit orbit

The order is the traversal order for the subgroup, translated by
the stored representative. The list length and random access to its
entries use the same traversal.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM

open Formula First First.Image
open GI.Faithful (Perm)
open GI.Position.Batches First.Quartic.Inflation First.Affine.Chart
open First.Quartic.LabelScheme GI.Auxiliary.SingleExponential.Components.Covering

variable {α : Type} {Γ : Context α} {s t : α → ℕ} {G : α → Type} [∀ i, Group (G i)]

variable {π : ∀ i, G i →* Perm (s i)} {D : ∀ i, Deck (G i)} {β : Type} {Δ : Context β}
variable {n : α → ℕ} {ρ : ∀ i, RightAction (G i) (Fin (n i))}

namespace Action

variable (a : Action Γ π ρ) (d : Display Γ π D)
    (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val))
    (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
include a d hx

theorem row_count :
    Num Γ (fun i => ((D i).rows (ρ i) (x i) (j i)).length) :=
  (Atom.Probe.count (l := fun i => (D i).trail (ρ i) (x i)) (f := fun i => π i)
    (a.trail d x hx)).congr fun _ => (List.length_map _).symm

include hj

theorem origin : Num Γ (fun i => ((D i).origin (ρ i) (x i) (j i)).val) :=
  a.act x hx _ (d.rep j hj)

theorem row (k : ∀ i, Fin ((D i).rows (ρ i) (x i) (j i)).length)
    (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => (((D i).rows (ρ i) (x i) (j i)).get (k i)).val) := by
  let l := fun i => (D i).trail (ρ i) (x i)
  let u := fun i => (k i).cast (show ((D i).rows (ρ i) (x i) (j i)).length =
    (l i).length from List.length_map _)
  let g := fun i => (l i).get (u i) * (D i).rep (j i)
  have h := Atom.Probe.get (l := l) (f := fun i => π i) (a.trail d x hx) d.degree
    (i := u) hk
  have hg : Scan.Table Γ (fun i => π i (g i)) :=
    Word.congr (h.mul (d.rep j hj) d.degree) fun i => by simp only [g,map_mul]
  apply (a.act x hx g hg).congr
  intro i
  exact congrArg Fin.val (List.getElem_map (f := fun u => (ρ i).act (x i) (u * (D i).rep (j i)))
    (l := l i) (i := (k i).val) (h := (k i).isLt)).symm

theorem rows :
    Word Γ (fun i => Codec.nat.list.put (((D i).rows (ρ i) (x i) (j i)).map Fin.val)) := by
  let l := fun i => (D i).rows (ρ i) (x i) (j i)
  let m := fun i => (l i).length
  have t := (a.liftFin m).row (d.liftFin m) (fun z => x z.1) (hx.liftFin m)
    (fun z => j z.1) (hj.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have h : Num Γ m := a.row_count d x hx j
  have e : Num Γ (fun i => ((l i).map Fin.val).length) :=
    h.congr fun _ => (List.length_map _).symm
  apply e.put.append
  apply (Restrict.flatMap_word (l := l) (f := fun _ y => Codec.nat.put y.val) h t.put).congr
  intro i
  rw [List.flatMap_map]

theorem incidence (y : ∀ i, Fin (n i)) (hy : Num Γ (fun i => (y i).val)) :
    Num Γ (fun i => bit (y i ∈ (D i).subset (ρ i) (x i) (j i))) := by
  let l := fun i => (D i).rows (ρ i) (x i) (j i)
  let m := fun i => (l i).length
  have t := (a.liftFin m).row (d.liftFin m) (fun z => x z.1) (hx.liftFin m)
    (fun z => j z.1) (hj.liftFin m) Sigma.snd (Num.finIndex Γ m)
  have h : Num Γ m := a.row_count d x hx j
  apply (bit_exists (q := fun i b => ((l i).get b).val = (y i).val) h
    (bit_eq_num t (hy.liftFin m))).congr
  intro i
  simp only [Fin.val_inj,← List.mem_iff_get,l,Deck.mem_rows]

end Action

end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
