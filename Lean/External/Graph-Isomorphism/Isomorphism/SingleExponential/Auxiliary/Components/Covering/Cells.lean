module

public import GIMachine.Auxiliary.SingleExponential.Components.Covering.Colors
public import Isomorphism.SingleExponential.Auxiliary.Components.Covering.Make
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Reading color cells from the displayed cover

Compress once in the original label group. Conjugate the resulting
list by the inverse source representative. A matching pair of colors
uses this list and the source-to-target transporter.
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

namespace Display

variable (h : Display Γ π D)
include h

theorem shrink : PermList Γ (fun i => (D i).shrink.map (π i)) :=
  Word.congr (h.generators.compressed h.degree) fun i =>
    congrArg (Codec.permutation _).list.put
      (Window.compress_map (π i) (h.faithful i) groupMember_spec groupMember_spec _)

theorem actionList (l : ∀ i, List (G i)) (hl : PermList Γ (fun i => (l i).map (π i))) :
    PermList Γ (fun i => (l i).map (D i).action.toPerm) := by
  let n := fun i => (l i).length
  have e := Atom.Probe.entries (l := l) (f := fun i => π i) hl h.degree
  exact Atom.Probe.mapTables (l := l) (fun i => (D i).action.toPerm)
    (Atom.Probe.count (l := l) (f := fun i => π i) hl)
    ((h.liftFin n).action (fun z => (l z.1).get z.2) e)

variable (j : ∀ i, (D i).Index) (hj : Num Γ (fun i => (j i).val))
    (k : ∀ i, (D i).Index) (hk : Num Γ (fun i => (k i).val))
include hj

theorem atRow : PermList Γ (fun i => ((D i).atRow (j i)).map (π i)) := by
  let l := fun i => (D i).shrink
  let n := fun i => (l i).length
  let f := fun i => π i ∘ (MulAut.conj ((D i).rep (j i))⁻¹).toMonoidHom
  have len := Atom.Probe.count (l := l) (f := fun i => π i) h.shrink
  have p := Atom.Probe.entries (l := l) (f := fun i => π i) h.shrink h.degree
  have v := h.rep j hj
  have r := h.degree.liftFin n
  have a := (((v.inv h.degree).liftFin n).mul p r).mul (v.liftFin n) r
  have hf : Scan.Table (Γ.bindFin n) (fun z => f z.1 ((l z.1).get z.2)) := by
    apply Word.congr a
    intro z
    simp only [f,Function.comp_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_inv_apply,
      map_mul,map_inv]
  apply Word.congr (Atom.Probe.mapTables (l := l) f len hf)
  intro i
  dsimp only
  rw [Deck.atRow,List.map_map]

include hk

theorem through : Scan.Table Γ (fun i => π i (((D i).rep (j i))⁻¹ * (D i).rep (k i))) :=
  Word.congr (((h.rep j hj).inv h.degree).mul (h.rep k hk) h.degree)
    fun i => by simp only [map_mul,map_inv]

theorem cell {x y : ∀ i, (D i).Index → ℕ}
    (hx : Num Γ (fun i => x i (j i))) (hy : Num Γ (fun i => y i (k i))) :
    Word Γ (fun i => Solvable.reply (π i) ((D i).cell (x i) (y i) (j i) (k i))) := by
  let P := fun i => x i (j i) = y i (k i)
  apply cases_word (P := P) (bit_eq_num hx hy)
  · let e := @Subtype.val α P
    have t := (Word.bit Γ true).append (Word.append (h.atRow j hj) (h.through j hj k hk))
    apply (t.reindex e).congr
    intro i
    rw [Deck.cell,ite_eq_left i.property]
    rfl
  · apply (Word.bit _ false).congr
    intro i
    rw [Deck.cell,ite_eq_right i.property]
    rfl

end Display
end GI.RAM.Auxiliary.SingleExponential.Components.CoverRAM
