module

public import GIMachine.First.Align.Roster
public import GIMachine.First.Image.Locate
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIMachine.Graph.Rooted.Formula.Vector

@[expose] public section

/-!
# Restricted permutations in an explicitly ordered list

There is no chosen equivalence from a finite set to an ordinal here.
The roster itself gives the injection into the old points. Looking up
the unique occurrence of an image computes the restricted permutation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Numbering

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.LabelScheme (bit_eq_num)

variable {α : Type} {Γ : Formula.Context α} {n k : α → ℕ}

theorem filtered (p : ∀ i, Fin (n i) → Bool) (hn : Num Γ n)
    (hp : Num (Γ.bindFin n) (fun z => bit (p z.1 z.2 = true))) :
    Word Γ (fun i => Codec.nat.list.put (((List.finRange (n i)).filter (p i)).map Fin.val)) := by
  let f := fun i x => if h : x < n i then bit (p i ⟨x,h⟩ = true) else 0
  have hf : Num (Γ.bindFin n) (fun z => f z.1 z.2.val) :=
    hp.congr fun z => by simp only [f,dite_eq_left z.2.isLt]
  apply (Align.points_word (f := f) hn (Num.const _ 1) hf).congr
  intro i
  have e : (fun j : Fin (n i) => decide (f i j.val = 1)) = p i := by
    funext j
    simp only [f,dite_eq_left j.isLt,bit_eq]
    cases p i j <;> rfl
  rw [Align.points_filter,e]

def indices {k n : ℕ} (r : Fin k → Fin n) :=
  (Codec.nat.vector k).put fun j => (r j).val

variable (r : ∀ i, Fin (k i) → Fin (n i)) (hr : Word Γ (fun i => indices (r i)))

include hr

theorem size : Num Γ k := by
  apply hr.headField.congr
  intro i
  exact (field_zero _ _).trans List.length_ofFn

theorem read (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (r i (j i)).val) :=
  (hr.field (hj.add (Num.const _ 1))).congr fun _ => field_vector _ _

theorem locate (hi : ∀ i, Function.Injective (r i))
    (j : ∀ i, Fin (k i)) (hj : Num Γ (fun i => (r i (j i)).val)) :
    Num Γ (fun i => (j i).val) := by
  have hx := read (Γ := Γ.bindFin k) (k := fun z => k z.1) (n := fun z => n z.1)
    (fun z => r z.1) (hr.liftFin k) Sigma.snd (Num.finIndex Γ k)
  apply firstFin (size r hr) (p := fun i x => (r i x).val = (r i (j i)).val)
    (bit_eq_num hx (hj.liftFin k)) j (fun _ => rfl)
  intro i t ht he
  exact ht.ne (congrArg Fin.val (hi i (Fin.ext he)))

theorem restrict (hi : ∀ i, Function.Injective (r i))
    (σ : ∀ i, Perm (n i)) (τ : ∀ i, Perm (k i))
    (eq : ∀ i j, r i (τ i j) = σ i (r i j)) (hs : Scan.Table Γ σ) :
    Scan.Table Γ τ := by
  have hx := read (Γ := Γ.bindFin k) (k := fun z => k z.1) (n := fun z => n z.1)
    (fun z => r z.1) (hr.liftFin k) Sigma.snd (Num.finIndex Γ k)
  apply Scan.table (size r hr)
  apply locate (Γ := Γ.bindFin k) (k := fun z => k z.1) (n := fun z => n z.1)
    (fun z => r z.1) (hr.liftFin k) (fun z => hi z.1) (fun z => τ z.1 z.2)
  exact ((hs.liftFin k).apply (j := fun z => r z.1 z.2) hx).congr fun z =>
    congrArg Fin.val (eq z.1 z.2).symm

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal.Numbering
