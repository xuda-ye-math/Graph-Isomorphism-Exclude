module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Numbering
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Concatenating and locating the coordinates of copied points

A point of the copied domain is specified by its type number and old
point. Neither projection alone need be injective. A simultaneous
equality test locates the unique pair in the two parallel columns.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Numbering

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α : Type} {Γ : Formula.Context α} {n m k : α → ℕ}

theorem repeated {x : α → ℕ} (hn : Num Γ n) (hx : Num Γ x) :
    Word Γ (fun i => Codec.nat.list.put (List.replicate (n i) (x i))) := by
  apply (Word.vector hn (f := fun i _ => x i) (hx.liftFin n)).congr
  intro i
  change Codec.nat.list.put (List.ofFn (fun _ : Fin (n i) => x i)) = _
  rw [List.ofFn_const]

theorem concatenate {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → List ℕ)
    (hl : Num Γ (fun i => (l i).length))
    (hf : Word (Γ.bindFin fun i => (l i).length)
      (fun z => Codec.nat.list.put (f z.1 ((l z.1).get z.2)))) :
    Word Γ (fun i => Codec.nat.list.put ((l i).flatMap (f i))) := by
  have hn : Num Γ (fun i => ((l i).flatMap (f i)).length) := by
    apply (Num.sumFin hl (f := fun i j => (f i ((l i).get j)).length)
      (Restrict.count_num hf)).congr
    intro i
    rw [List.length_flatMap,← Fin.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map (l i) (fun x => (f i x).length))
  have body := Restrict.flatMap_word (l := l) (f := fun i x => fields (f i x)) hl
    (Atom.Pointwise.payload hf)
  apply (hn.put.append body).congr
  intro i
  change _ = Codec.nat.put ((l i).flatMap (f i)).length ++
    ((l i).flatMap (f i)).flatMap Codec.nat.put
  rw [List.flatMap_assoc]
  rfl

theorem locatePair (r : ∀ i, Fin (k i) → Fin (n i)) (s : ∀ i, Fin (k i) → Fin (m i))
    (hr : Word Γ (fun i => indices (r i))) (hs : Word Γ (fun i => indices (s i)))
    (hi : ∀ i x y, r i x = r i y → s i x = s i y → x = y)
    (j : ∀ i, Fin (k i))
    (hx : Num Γ (fun i => (r i (j i)).val)) (hy : Num Γ (fun i => (s i (j i)).val)) :
    Num Γ (fun i => (j i).val) := by
  have h₁ := read (Γ := Γ.bindFin k) (k := fun z => k z.1) (n := fun z => n z.1)
    (fun z => r z.1) (hr.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have h₂ := read (Γ := Γ.bindFin k) (k := fun z => k z.1) (n := fun z => m z.1)
    (fun z => s z.1) (hs.liftFin k) Sigma.snd (Num.finIndex Γ k)
  have e := bit_and (bit_eq_num h₁ (hx.liftFin k)) (bit_eq_num h₂ (hy.liftFin k))
  apply firstFin (size r hr)
    (p := fun i x => (r i x).val = (r i (j i)).val ∧ (s i x).val = (s i (j i)).val)
    e j (fun _ => ⟨rfl,rfl⟩)
  rintro i t ht ⟨hr,hs⟩
  exact ht.ne (congrArg Fin.val (hi i _ _ (Fin.ext hr) (Fin.ext hs)))

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Numbering
