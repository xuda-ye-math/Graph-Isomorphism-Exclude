module

public import GIMachine.First.Meet.Generators
public import GIMachine.Graph.Rooted.Formula.Vector
public import GIMachine.Graph.Rooted.Packet.Read

@[expose] public section

/-!
# Reading and writing the numbered rows

Indices in the formulas are zero-based. Values are kept in their
one-based wire convention. The transformation adds or removes one
block point, without changing the order of any records.
-/

namespace GI.RAM.First.Meet

open GI.Faithful Formula

variable {p n : ℕ} {α : Type}

def writeRow (n : ℕ) (f : ℕ → ℕ) :=
  Codec.nat.put n ++ (List.range n).flatMap (fun i => Codec.nat.put (f i))

def padRow (p : ℕ) (f : ℕ → ℕ) :=
  Codec.nat.put (p+1) ++ (Codec.nat.put 1 ++
    (List.range p).flatMap (fun i => Codec.nat.put (f i+1)))

theorem produce (f : ℕ → Bits) (v : Fin n → α) (c : α → Bits)
    (h : ∀ j : Fin n, f j.val = c (v j)) :
    (List.range n).flatMap f = (List.ofFn v).flatMap c := by
  rw [← flatMap_range,List.flatMap_def,List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext h))

theorem produce_list (f : ℕ → Bits) (v : List α) (c : α → Bits)
    (h : ∀ j : Fin v.length, f j.val = c (v.get j)) :
    (List.range v.length).flatMap f = v.flatMap c := by
  have e := produce f v.get c h
  rwa [List.ofFn_get] at e

theorem writeRow_eq (f : ℕ → ℕ) (σ : Perm p)
    (hf : ∀ i : Fin p, f i.val = (σ i).val+1) :
    writeRow p f = (Codec.permutation p).put σ := by
  rw [writeRow,permutation_put,entries]
  apply congrArg (List.append _)
  apply produce
  intro i
  rw [hf]
  rfl

theorem padRow_eq {σ : Perm p} {τ : Perm n} (h : Extends σ τ) (f : ℕ → ℕ)
    (hf : ∀ i : Fin p, f i.val = (σ i).val+1) :
    padRow p f = (Codec.permutation n).put τ := by
  obtain ⟨rfl',first,rest⟩ := h
  subst n
  rw [padRow,permutation_put,entries,List.ofFn_succ,List.flatMap_cons]
  have e : (Codec.label (p+1)).put (τ 0) = Codec.nat.put 1 :=
    congrArg (fun x => Codec.nat.put (x+1)) (first 0 rfl)
  rw [e]
  apply congrArg (List.append _)
  apply congrArg (List.append _)
  apply produce
  intro i
  change Codec.nat.put (f i.val+1) = Codec.nat.put ((τ i.succ).val+1)
  rw [hf,rest i.succ i rfl]

theorem identity_pad (n : ℕ) (hn : n = p+1) :
    padRow p (fun i => i+1) = (Codec.permutation n).put 1 :=
  padRow_eq (σ := (1 : Perm p)) (τ := 1)
    ⟨hn,fun _ h => h,fun _ _ h => h⟩ _ (fun _ => rfl)

def image (stride : ℕ) (w : Bits) (i j : ℕ) :=
  field w (stride*i+j+2)

theorem value_at (σ : Perm p) (j : Fin p) (tail : Bits) :
    field ((Codec.permutation p).put σ ++ tail) (j.val+1) = (σ j).val+1 := by
  obtain ⟨_,h⟩ := readField_perm σ j tail
  rw [permutation_put,List.append_assoc,field_succ,field,h]

theorem skip_perm (σ : Perm p) (tail : Bits) (j : ℕ) :
    field ((Codec.permutation p).put σ ++ tail) (p+1+j) = field tail j := by
  rw [permutation_fields]
  simpa only [tableValues,List.length_cons,List.length_map,List.length_ofFn]
    using field_skip (tableValues σ) tail j

theorem image_eq (stride : ℕ) (record : α → Bits) (first : α → Perm p)
    (read : ∀ (x : α) (tail : Bits) (j : Fin p),
      field (record x ++ tail) (j.val+1) = (first x j).val+1)
    (skip : ∀ (x : α) (tail : Bits) (j : ℕ), field (record x ++ tail) (stride+j) = field tail j)
    (xs : List α) (count : ℕ) (tail : Bits) (i : Fin xs.length) (j : Fin p) :
    image stride (Codec.nat.put count ++ (xs.flatMap record ++ tail)) i.val j.val =
      (first (xs.get i) j).val+1 := by
  suffices e : field (xs.flatMap record ++ tail) (stride*i.val+j.val+1) =
      (first (xs.get i) j).val+1 by
    rw [image,field_succ]
    exact e
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    rw [List.flatMap_cons,List.append_assoc]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.mul_zero,Nat.zero_add]
      exact read x _ j
    | succ i =>
      rw [Fin.val_succ,Nat.mul_succ,
        show stride*i.val+stride+j.val+1 = stride+(stride*i.val+j.val+1) by omega,skip]
      exact ih i

end GI.RAM.First.Meet
