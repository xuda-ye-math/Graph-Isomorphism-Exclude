module

public import GIMachine.First.Affine.Refine.Cosets.Select
public import GIMachine.First.Image.Visible

@[expose] public section

/-!
# Equality tests in an arbitrary normal quotient

Checking whether two visible generators give the same coset reduces
to a membership test on their quotient. Comparing a candidate to every
earlier entry yields a computable bit for its first occurrence.
-/

noncomputable section

namespace GI.RAM.First.Affine.Refine.Cosets

open Formula GI.Tables.Fixed Image

variable {d k : ℕ} {x : ImageTask d k} (B : Node x)

def same (g t : x.P) :=
  (Transversal.right B.group).act 1 g = (Transversal.right B.group).act 1 t

theorem same_iff (g t : x.P) : same B g t ↔ g / t ∈ B.group := by
  rw [same,Transversal.right_one,Transversal.right_one]
  exact QuotientGroup.eq_iff_div_mem

def fresh (xs : List x.P) (i : Fin xs.length) :=
  Fresh (Transversal.right B.group) 1 xs i

def pick (xs : List x.P) (i : Fin xs.length) :=
  letI := B.membership
  keep (Transversal.right B.group) 1 xs i

def prune (xs : List x.P) :=
  letI := B.membership
  Sift.prune (Transversal.right B.group) 1 xs

theorem prune_pick (xs : List x.P) : prune B xs = (List.ofFn (pick B xs)).flatten := by
  let := B.membership
  exact prune_eq (Transversal.right B.group) 1 xs

theorem pick_yes (xs : List x.P) (i : Fin xs.length) (h : fresh B xs i) :
    pick B xs i = [xs.get i] := by
  unfold pick keep
  exact ite_eq_left h

theorem pick_no (xs : List x.P) (i : Fin xs.length) (h : ¬fresh B xs i) :
    pick B xs i = [] := by
  unfold pick keep
  exact ite_eq_right h

variable {α : Type} {Γ : Context α} {D K : α → ℕ}
    {X : (a : α) → ImageTask (D a) (K a)}
    {L : (a : α) → Node (X a)}
    {g t : (a : α) → (X a).P} {xs : (a : α) → List (X a).P}

theorem same_num (h : Image.Data Γ X) (hb : Given Γ X L)
    (hg : Scan.Table Γ (fun a => (g a).val)) (ht : Scan.Table Γ (fun a => (t a).val)) :
    Num Γ (fun a => bit (same (L a) (g a) (t a))) := by
  have hd : Scan.Table Γ (fun a => (g a / t a).val) := by
    apply Word.congr (hg.mul (ht.inv h.size) h.size)
    intro a
    simp [div_eq_mul_inv]
  exact (h.member hb (g := fun a => g a / t a) hd).congr
    (fun a => by rw [same_iff])

theorem compare_entries (h : Image.Data Γ X) (hb : Given Γ X L) (hl : Visible Γ X xs)
    (i j : (a : α) → Fin (xs a).length)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => bit (same (L a) ((xs a).get (j a)) ((xs a).get (i a)))) :=
  same_num h hb (g := fun a => (xs a).get (j a)) (t := fun a => (xs a).get (i a))
    (h.entry hl (i := j) hj) (h.entry hl (i := i) hi)

theorem compare_all (h : Image.Data Γ X) (hb : Given Γ X L) (hl : Visible Γ X xs)
    (i : (a : α) → Fin (xs a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num (Γ.bindFin (fun a => (xs a).length))
      (fun z => bit (same (L z.1) ((xs z.1).get z.2) ((xs z.1).get (i z.1)))) := by
  let m := fun a => (xs a).length
  exact compare_entries (D := fun z : Σ a, Fin (m a) => D z.1)
    (K := fun z => K z.1) (X := fun z => X z.1) (L := fun z => L z.1)
    (xs := fun z => xs z.1) (Γ := Γ.bindFin m)
    (h.liftFin m) (PermList.liftFin hb m) (PermList.liftFin hl m)
    (fun z => i z.1) (fun z => z.2) (hi.liftFin m) (Num.finIndex Γ m)

theorem fresh_num (h : Image.Data Γ X) (hb : Given Γ X L) (hl : Visible Γ X xs)
    (i : (a : α) → Fin (xs a).length) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => bit (fresh (L a) (xs a) (i a))) := by
  let m := fun a => (xs a).length
  have eq := compare_all h hb hl i hi
  have test := (Num.finIndex Γ m).iteLt (hi.liftFin m) eq (Num.const _ 0)
  apply (bit_isZero ((Image.Data.count hl).sumFin
    (f := fun a j => if j.val < (i a).val then
      bit (same (L a) ((xs a).get j) ((xs a).get (i a))) else 0) test)).congr
  intro a
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [fresh,Fresh,same]

end GI.RAM.First.Affine.Refine.Cosets
