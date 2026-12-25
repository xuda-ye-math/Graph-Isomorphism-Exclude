module

public import GIMachine.Quartic.Field.Fin

@[expose] public section

/-!
# Formulas on numbered matrices

Vectors and matrices are arrays of canonical residue fields. A
matrix can be filled by an entry formula under a pair of finite
loop indices, without listing any element of the vector space.
-/

namespace GI.RAM.Quartic.Affine.Radical

open Formula

variable {α : Type} {Γ : Context α} {p m n : α → ℕ}
    {v : ∀ a, Fin (n a) → ZMod (p a)}
    {M : ∀ a, Matrix (Fin (m a)) (Fin (n a)) (ZMod (p a))}

theorem collect {T : Type} (c : Codec T) {f : ∀ a, Fin (n a) → T}
    (hn : Num Γ n) (hf : Word (Γ.bindFin n) (fun z => c.put (f z.1 z.2))) :
    Word Γ (fun a => c.list.put ((List.finRange (n a)).map (f a))) := by
  have body := Word.tabulateFin hn (f := fun a i => c.put (f a i)) hf
  apply (hn.put.append body).congr
  intro a
  simp only [Codec.list, List.length_map, List.length_finRange, List.map_map,
    List.ofFn_eq_map, List.flatMap_def, Function.comp_def]

theorem vector_word (hn : Num Γ n)
    (h : Coeff (Γ.bindFin n) (fun z => v z.1 z.2)) :
    Word Γ (fun a => Coeff.finVector (v a)) :=
  collect Codec.nat (f := fun a i => (v a i).val) hn h.put

theorem vector_at (hv : Word Γ (fun a => Coeff.finVector (v a)))
    (i : ∀ a, Fin (n a)) (hi : Num Γ (fun a => (i a).val)) :
    Coeff Γ (fun a => v a (i a)) := by
  let j := fun a => (i a).cast List.length_finRange.symm
  unfold Coeff.finVector at hv
  apply (Coeff.get hv (j := j) hi).congr
  intro a
  simp only [j, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
  rfl

theorem matrix_rows (hm : Num Γ m)
    (h : Word (Γ.bindFin m) (fun z => Coeff.finVector (M z.1 z.2))) :
    Word Γ (fun a => Coeff.finMatrix (M a)) :=
  collect Codec.nat.list (f := fun a i =>
    (List.finRange (n a)).map fun j => (M a i j).val) hm h

theorem matrix_at (hn : Num Γ n) (h : Word Γ (fun a => Coeff.finMatrix (M a)))
    (i : ∀ a, Fin (m a)) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => Coeff.finVector (M a (i a))) := by
  let j := fun a => (i a).cast List.length_finRange.symm
  unfold Coeff.finMatrix at h
  apply (Coeff.row (Coeff.fin_length hn) h (i := j) hi).congr
  intro a
  simp only [j, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast]
  rfl

theorem entry (hn : Num Γ n) (h : Word Γ (fun a => Coeff.finMatrix (M a)))
    (i : ∀ a, Fin (m a)) (j : ∀ a, Fin (n a))
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Coeff Γ (fun a => M a (i a) (j a)) :=
  vector_at (matrix_at hn h i hi) j hj

theorem matrix_word (hm : Num Γ m) (hn : Num Γ n)
    (f : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ k b, Δ.val (r k) b = Γ.val k (e b)) →
      ∀ (i : ∀ b, Fin (m (e b))) (j : ∀ b, Fin (n (e b))),
        Num Δ (fun b => (i b).val) → Num Δ (fun b => (j b).val) →
        Coeff Δ (fun b => M (e b) (i b) (j b))) :
    Word Γ (fun a => Coeff.finMatrix (M a)) := by
  let k := fun z : Σ a, Fin (m a) => n z.1
  let Δ := (Γ.bindFin m).bindFin k
  apply matrix_rows hm
  apply vector_word (hn.liftFin m)
  exact f Δ (fun z => z.1.1) (fun t => some (some t)) (fun _ _ => rfl)
    (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ m).liftFin k) (Num.finIndex _ k)

end GI.RAM.Quartic.Affine.Radical
