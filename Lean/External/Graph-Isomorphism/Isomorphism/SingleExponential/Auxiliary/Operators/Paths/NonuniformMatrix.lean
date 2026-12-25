module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformEmbed

@[expose] public section

/-!
# Reading block matrices by their two block indices
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

attribute [local irreducible] vertexNum pairDeck pairAt standardBasis Row.block


namespace Row

variable (r : Row)

abbrev Pos := Option r.Opt

def code : r.Pos ≃ Fin (1 + r.count) :=
  (Equiv.optionCongr r.options.symm).trans (optionFinEquiv r.count)

theorem code_none : (r.code none).val = 0 := rfl

theorem code_some (s : r.Opt) : (r.code (some s)).val = 1 + (r.options.symm s).val := rfl

theorem code_zero (x : r.Pos) : (r.code x).val = 0 ↔ x = none :=
  Fin.val_inj (b := r.code none) |>.trans r.code.injective.eq_iff

theorem matrix_entry (T : r.cell.Alg) (k : Fin (r.width * r.width)) :
    r.ambient.repr T k = r.side
      (T (r.code.symm k.divNat.divNat) (r.code.symm k.modNat.divNat))
      k.divNat.modNat k.modNat.modNat :=
  cellAmbientBasis_repr r.cell r.options r.base.2 T k

end Row

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

def BlockWords (Γ : Context α) (r : α → Row) (M : ∀ i, (r i).cell.Alg) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ x y : ∀ i, (r (e i)).Pos, Num Δ (fun i => ((r (e i)).code (x i)).val) →
      Num Δ (fun i => ((r (e i)).code (y i)).val) →
      Word Δ (fun i => vector (r (e i)).block (M (e i) (x i) (y i)))

namespace Seen

variable (h : Seen Γ r)
include h

theorem byBlock (x : ∀ i, (r i).Pos) (hx : Num Γ (fun i => ((r i).code (x i)).val))
    (f : ∀ i, (r i).Pos → Bits) (hn : Word Γ (fun i => f i none))
    (hs : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ s : ∀ i, (r (e i)).Opt, Num Δ (fun i => ((r (e i)).a.idx.symm (s i).val).val) →
      Word Δ (fun i => f (e i) (some (s i)))) :
    Word Γ (fun i => f i (x i)) := by
  have h0 : Num Γ (fun i => bit (x i = none)) :=
    (First.Quartic.LabelScheme.bit_eq_num hx (Num.const _ 0)).congr fun i => congrArg bit (propext ((r i).code_zero _))
  apply cases_word h0
  · let e := @Subtype.val α (fun i => x i = none)
    exact (hn.reindex e).congr fun i => congrArg (f (e i)) i.property.symm
  · let e := @Subtype.val α (fun i => x i ≠ none)
    let s := fun i : Subtype (fun i => x i ≠ none) =>
      (x (e i)).get (Option.isSome_iff_ne_none.mpr i.property)
    have he : ∀ i, some (s i) = x (e i) := fun i => Option.some_get _
    have k : Num (Γ.reindex e) (fun i => ((r (e i)).options.symm (s i)).val) := by
      apply ((hx.reindex e).sub (Num.const _ 1)).congr
      intro i
      simp only [Function.comp_apply, ← he i, Row.code_some, Nat.add_sub_cancel_left]
    have u := (h.weaken (Δ := Γ.reindex e) (e := e) ⟨id, fun _ _ => rfl⟩).option _ k
    have v := hs (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩ s
      (u.congr fun i => by rw [Equiv.apply_symm_apply])
    exact v.congr fun i => congrArg (f (e i)) (he i)

theorem matrix (T : ∀ i, (r i).cell.Alg) (ht : BlockWords Γ r T) :
    Word Γ (fun i => vector (r i).ambient (T i)) := by
  let m := fun i => (r i).width * (r i).width
  let k := fun z : Σ i, Fin (m i) => z.2
  have a := View.split (m := fun z : Σ i, Fin (m i) => (r z.1).width)
    (n := fun z => (r z.1).width) k (h.width.liftFin m) (Num.finIndex Γ m)
  have b := View.split (m := fun z : Σ i, Fin (m i) => 1 + (r z.1).count)
    (n := fun z => (r z.1).base.1) (fun z => (k z).divNat) (h.size.liftFin m) a.1
  have c := View.split (m := fun z : Σ i, Fin (m i) => 1 + (r z.1).count)
    (n := fun z => (r z.1).base.1) (fun z => (k z).modNat) (h.size.liftFin m) a.2
  let x := fun z : Σ i, Fin (m i) => (r z.1).code.symm (k z).divNat.divNat
  let y := fun z : Σ i, Fin (m i) => (r z.1).code.symm (k z).modNat.divNat
  have u := ht (Δ := Γ.bindFin m) (e := Sigma.fst) ⟨some, fun _ _ => rfl⟩ x y
    (b.1.congr fun z => congrArg Fin.val ((r z.1).code.apply_symm_apply _).symm)
    (c.1.congr fun z => congrArg Fin.val ((r z.1).code.apply_symm_apply _).symm)
  refine pack_residues (fun i => (r i).ambient) T (h.width.mul h.width) ?_
  exact (Square.entry (n := fun z : Σ i, Fin (m i) => (r z.1).base.1)
    (A := fun z => (r z.1).Op)
    (fun z => (r z.1).block) (fun z => (r z.1).side)
    (fun z => (r z.1).block_repr) (h.size.liftFin m)
    (fun z => T z.1 (x z) (y z)) u (fun z => (k z).divNat.modNat)
    (fun z => (k z).modNat.modNat) b.2 c.2).congr fun z => ((r z.1).matrix_entry _ _).symm

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
