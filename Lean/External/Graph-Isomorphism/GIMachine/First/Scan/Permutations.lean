module

public import GIMachine.First.Scan.Search
public import GIMachine.First.Restrict.Traversal

@[expose] public section

/-!
# Operations on numbered permutation tables

Products, inverses and equality are computed directly from their
one-based image fields. Preimage search uses uniqueness and a bounded
sum. Empty domains require no special register convention.
-/

namespace GI.RAM.First.Scan

open Formula
open GI.Faithful (Perm)

variable {n : ℕ}

def value (p : Perm n) (i : ℕ) := field ((Codec.permutation n).put p) (i+1) - 1

theorem value_eq (p : Perm n) (i : Fin n) : value p i.val = (p i).val := by
  obtain ⟨_,h⟩ := readField_perm p i []
  rw [value, ← List.append_nil ((Codec.permutation n).put p), permutation_put,
    List.append_assoc, field_succ, field, h]
  rfl

theorem inverse_eq (p : Perm n) (i : Fin n) :
    Restrict.seek n (value p) i.val = (p⁻¹ i).val := by
  apply Restrict.seek_unique
  intro j
  rw [value_eq, Fin.val_inj]
  exact (Equiv.eq_symm_apply _).symm

def distance (p r : Perm n) := ∑ i : Fin n, if (p i).val = (r i).val then 0 else 1

theorem distance_eq (p r : Perm n) : distance p r = 0 ↔ p = r := by
  rw [distance, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ, true_implies, Fin.val_inj, ite_eq_left_iff, one_ne_zero,
    imp_false, not_not]
  exact Equiv.ext_iff.symm

variable {α : Type} {Γ : Context α} {k i : α → ℕ} {p r : (a : α) → Perm (k a)}

def Table (Γ : Context α) {k : α → ℕ} (p : (a : α) → Perm (k a)) :=
  Word Γ (fun a => (Codec.permutation (k a)).put (p a))

theorem table (hk : Num Γ k)
    (hf : Num (Γ.bindFin k) (fun z => (p z.1 z.2).val)) : Table Γ p := by
  have e := Word.tabulateFin hk (f := fun a j => Codec.nat.put ((p a j).val+1))
    (hf.add (Num.const _ 1)).put
  apply (hk.put.append e).congr
  intro a
  rw [permutation_put, entries, List.flatMap_def, List.map_ofFn]
  rfl

namespace Table

theorem identity (hk : Num Γ k) : Table Γ (fun a => (1 : Perm (k a))) :=
  table hk (Num.finIndex Γ k)

theorem liftFin (hp : Table Γ p) (n : α → ℕ) :
    Table (Γ.bindFin n) (fun z => p z.1) := Word.liftFin hp n

theorem read (hp : Table Γ p) (hi : Num Γ i) :
    Num Γ (fun a => value (p a) (i a)) :=
  (Word.field hp (hi.add (Num.const _ 1))).sub (Num.const _ 1)

theorem apply (hp : Table Γ p) {j : (a : α) → Fin (k a)}
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => (p a (j a)).val) :=
  (hp.read hj).congr (fun a => value_eq (p a) (j a))

theorem mul (hp : Table Γ p) (hr : Table Γ r) (hk : Num Γ k) :
    Table Γ (fun a => p a * r a) :=
  table hk ((hp.liftFin k).apply ((hr.liftFin k).apply (j := Sigma.snd) (Num.finIndex Γ k)))

theorem inv (hp : Table Γ p) (hk : Num Γ k) : Table Γ (fun a => (p a)⁻¹) := by
  let Δ := Γ.bindFin k
  have h : Table Δ (fun z => p z.1) := hp.liftFin k
  have val : Num Δ.bind (fun z => value (p z.1.1) z.2) :=
    (Word.field (Word.lift h) ((Num.index Δ).add (Num.const _ 1))).sub (Num.const _ 1)
  have v := Restrict.seek_num (f := fun z : Σ a, Fin (k a) => value (p z.1))
    (hk.liftFin k) val (Num.finIndex Γ k)
  exact table hk (v.congr (fun z => inverse_eq (p z.1) z.2))

theorem distance_num (hp : Table Γ p) (hr : Table Γ r) (hk : Num Γ k) :
    Num Γ (fun a => distance (p a) (r a)) := by
  have x := (hp.liftFin k).apply (j := Sigma.snd) (Num.finIndex Γ k)
  have y := (hr.liftFin k).apply (j := Sigma.snd) (Num.finIndex Γ k)
  exact Num.sumFin hk (f := fun a j => if (p a j).val = (r a j).val then 0 else 1)
    (x.iteEq y (Num.const _ 0) (Num.const _ 1))

end Table

end GI.RAM.First.Scan
