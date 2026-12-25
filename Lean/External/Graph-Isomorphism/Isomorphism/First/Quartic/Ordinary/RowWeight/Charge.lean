module

public import Isomorphism.First.Quartic.Ordinary.RowWeight.Simple
public import Isomorphism.First.Quartic.Ordinary.RowMarks.Factor
public import GIMachine.Quartic.Affine.Height.Enumerate.Result
public import GIMachine.Quartic.Affine.Height.Lists

@[expose] public section

/-!
# Evaluating one chief-section charge

Restriction to the upper node preserves the ambient permutation tables.
For a nonempty list the first simple projection suffices. Its multiplicity
is computed from the order of the section, not from the list length.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.RAM.Quartic GI.Service GI.Vector.Affine.Search GI.Abelian.Heavy
open GI.Quartic.Large.Linear.Engine.Order (binary_order)

variable {α : Type} {Γ : Formula.Context α}

private def value (v : Atom.View) (s : List v.G)
    (hs : listGroup s = ⊤) (n : ℕ) (l : List (MapAt v)) : ℕ :=
  match l with
  | [] => Compute.abelian (Fintype.card v.X) n
  | y :: _ => Compute.factorMass y s hs n

private theorem first_eq (v : Atom.View) (s : List v.G)
    (hs : listGroup s = ⊤) (n : ℕ) (l : List (MapAt v)) (hn : l.length ≠ 0) :
    Compute.factorMass (l.get ⟨0,Nat.pos_of_ne_zero hn⟩) s hs n = value v s hs n l := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

private theorem read_first (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (hs : ∀ i, listGroup (s i) = ⊤)
    (l : ∀ i, List (MapAt (v i))) (h : Visible Γ v s l)
    (hm : Num Γ (fun i => Fintype.card (v i).X))
    {n : α → ℕ} (hn : Word Γ (fun i => Binary.code (n i))) (hnz : ∀ i, n i ≠ 0) :
    Num Γ (fun i => value (v i) (s i) (hs i) (n i) (l i)) := by
  apply cases_word (P := fun i => (l i).length = 0) (bit_isZero h.count)
  · let e := @Subtype.val α (fun i => (l i).length = 0)
    apply Word.congr (abelian_mass (hm.reindex e) (hn.reindex e) (fun i => hnz (e i))).ones
    intro i
    simp only [List.length_eq_zero_iff.mp i.property,e,Function.comp_apply,value]
  let e := @Subtype.val α (fun i => (l i).length ≠ 0)
  let k := fun i => (⟨0,Nat.pos_of_ne_zero i.property⟩ : Fin (l (e i)).length)
  have visible : Visible (Γ.reindex e) (fun i => v (e i)) (fun i => s (e i))
      (fun i => l (e i)) := by
    let t := fun z : Σ i, Fin (l (e i)).length => (⟨e z.1,z.2⟩ : Σ i, Fin (l i).length)
    refine ⟨h.count.reindex e,⟨?_,?_⟩⟩
    · apply h.items.degree.pull t (fun i => i)
      rintro (_ | i) x <;> rfl
    apply Word.pull h.items.images t (fun i => i)
    rintro (_ | i) x <;> rfl
  have hx := RowMarks.select_factor visible k (Num.const _ 0)
  apply Word.congr (factor (fun i => v (e i)) (fun i => s (e i)) (fun i => hs (e i))
    (fun i => (l (e i)).get (k i)) hx (hn.reindex e) (fun i => hnz (e i))).ones
  intro i
  simp only [e,k]
  exact congrArg ones (first_eq (v i.val) (s i.val) (hs i.val) (n i.val) (l i.val) i.property)

theorem charge (v : α → Atom.View) (B U : ∀ i, NodeAt (v i))
    (l : ∀ i, Layer (B i).group (U i).group) (hn : Num Γ (fun i => (v i).n))
    (hb : Shown Γ v (fun i => (B i).gens)) (hu : Shown Γ v (fun i => (U i).gens)) :
    Num Γ (fun i => Compute.charge (v i).D (B i) (U i) (l i)) := by
  let w := fun i => (v i).restrict (U i).group
  have hw : Shown Γ w (fun i => Compute.full (U i)) :=
    expand (v := v) (fun i => (U i).group) (fun i => (U i).generated) hu
  have hk : Shown Γ w (fun i => (Compute.inside (B i) (U i) (l i).strict.le).gens) := by
    apply Word.congr hb
    intro i
    apply congrArg (Codec.permutation _).list.put
    change _ = (liftList (U i).group (B i).gens ((B i).generated.le.trans (l i).strict.le)).map ((v i).act ∘ (U i).group.subtype)
    rw [← List.map_map,liftList_map]
  have hl := enumerates w (fun i => Compute.full (U i)) (fun i => Compute.generated (U i))
    (fun i => Compute.inside (B i) (U i) (l i).strict.le) hn hw hk
  have hs := Binary.div (binary_order v _ hn hu) (binary_order v _ hn hb)
  have hz (i : α) : Compute.size (v i).D (B i) (U i) ≠ 0 := by
    let _ : Finite (v i).G := Finite.of_injective _ (v i).faithful
    rw [Compute.size_eq _ _ _ (l i).strict.le]
    exact Nat.card_pos.ne'
  apply (read_first w _ (fun i => Compute.generated (U i)) _ hl
    (hn.congr fun i => (v i).size.symm) hs hz).congr
  intro i
  unfold Compute.charge
  change value (w i) (Compute.full (U i)) (Compute.generated (U i))
    (Compute.size (v i).D (B i) (U i)) (Compute.projections (v i).D (B i) (U i) (l i)) = _
  cases Compute.projections (v i).D (B i) (U i) (l i) <;> rfl

end GI.Quartic.OrdinaryRAM.Regular.Rows.Weight

