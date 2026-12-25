module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Prime.Visible

@[expose] public section

/-!
# Reading the ordered base points outside a batch
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)

open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover Local

variable {α : Type} {Γ : Context α} {A : α → Board} {I : ∀ i, Finset (A i).X}

theorem complement (h : Shown Γ A I) : Shown Γ A (fun i => (I i)ᶜ) := by
  let n := fun i => (A i).n
  apply Shown.make (Shown.size h)
  have b := Shown.atSlot (Γ := Γ.bindFin n) (A := fun z => A z.1) (I := fun z => I z.1)
    (h.liftFin n) Sigma.snd (Num.finIndex Γ n)
  exact (bit_not b).congr fun _ => congrArg bit (propext Finset.mem_compl.symm)

theorem select_values (h : Shown Γ A I) (f : ∀ i, (A i).X → ℕ)
    (w : Word Γ (fun i => Codec.nat.list.put ((A i).d.points.map (f i)))) :
    Word Γ (fun i => Codec.nat.list.put (((A i).d.inside (I i)).map (f i))) := by
  let l := fun i => (A i).d.inside (I i)
  let m := fun i => (l i).length
  have hm : Num Γ m := (Shown.card h).congr fun _ => (GI.Tables.Subset.Domain.inside_length ..).symm
  have hr := Shown.inside h
  have hj : Num (Γ.bindFin m) (fun z => ((A z.1).rank ((l z.1).get z.2)).val) := by
    let s := fun i => (l i).map fun x => ((A i).rank x).val
    let j : ∀ z : Σ i, Fin (m i), Fin (s z.1).length :=
      fun z => ⟨z.2.val,by unfold s; rw [List.length_map]; exact z.2.isLt⟩
    apply (Restrict.get_num (xs := fun z : Σ i, Fin (m i) => s z.1)
      (hr.liftFin m) (i := j) (Num.finIndex Γ m)).congr
    intro z
    simp only [s,j,List.get_eq_getElem,List.getElem_map]
  have hw := (w.liftFin m).field (hj.add (Num.const _ 1))
  have values : Num (Γ.bindFin m) (fun z => f z.1 ((l z.1).get z.2)) := by
    apply hw.congr
    intro z
    let X := A z.1
    let x := (l z.1).get z.2
    let k := X.rank x
    let y := X.d.points.map (f z.1)
    have hlt : k.val < y.length := by
      unfold y
      rw [List.length_map,Ordered.length]
      exact k.isLt
    change field (Codec.nat.put y.length ++ fields y) (k.val+1) = _
    rw [field_succ,field_fields y _ hlt]
    unfold y at hlt ⊢
    rw [List.getElem_map]
    exact congrArg (f z.1) (X.rank.symm_apply_apply x)
  have hf := Restrict.map_fields_word (l := l) (f := f) hm values
  apply (hm.put.append hf).congr
  intro i
  change _ = Codec.nat.put ((l i).map (f i)).length ++ _
  rw [List.length_map]
  rfl

theorem outside {a : α → Task} {B : ∀ i, Finset (board (a i)).X}
    (h : EqualizerRAM.Exposed Γ (fun i => (a i).N.R) (fun i => (a i).S.v))
    (hI : Shown Γ (board ∘ a) B) :
    Word Γ (fun i => Codec.nat.list.put
      ((((a i).N.R.positions.filter fun p => decide (p ∉ B i)).map
        (a i).N.R.domain.anchor).map fun q => ((a i).S.v q).val)) := by
  apply (select_values (complement hI)
    (fun i x => ((a i).S.v ((a i).N.R.domain.anchor x)).val) h.marks).congr
  intro i
  simp only [Function.comp_apply,GI.Tables.Subset.Domain.inside,List.map_map,
    Finset.mem_compl]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime

