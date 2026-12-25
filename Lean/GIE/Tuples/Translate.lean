module

public import GIE.Tuples.Coset

@[expose] public section

/-! # Executing the two target permutations without expanding the tuple domain -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

open GI.RAM.First.Quartic.Inflation GIE.Machine

variable {α : Type} {Γ : Context α} {u c k : α → ℕ}
  {r : ∀ i, Perm (Fin (c i))} {g : ∀ i, Perm (Fin (u i))}

theorem renamed {x : ∀ i, Tuple (k i) (u i)}
    (hg : Scan.Table Γ g) (h : Word Γ (fun i => arg (x i))) :
    Word Γ (fun i => arg (rename (g i) (x i))) := by
  let n i := (x i).val.length
  have p : Wire.Records Γ (fun _ => letter) (fun i => (x i).val) := h
  have a := letter_num (Γ := Γ.bindFin n) (a := fun z => (x z.1).val.get z.2) p.entries
  exact p.map (B := fun i => Fin (u i)) (g := fun _ => letter) (fun i => g i)
    ((hg.liftFin n).apply (j := fun z => (x z.1).val.get z.2) a).put

theorem changed_word {x : ∀ i, Weighted (Raw (c i) (k i) (u i))}
    (hr : Scan.Table Γ r) (hg : Scan.Table Γ g) (h : Word Γ (fun i => word raw (x i))) :
    Word Γ (fun i => word raw (Weighted.map (change (r i) (g i)) (x i))) := by
  obtain ⟨w,b⟩ := readPair h
  obtain ⟨m,v⟩ := readNat w
  let n i := (x i).key.2.length
  have p : Wire.Records Γ (fun _ => arg) (fun i => (x i).key.2) := v
  have e := renamed (Γ := Γ.bindFin n) (k := fun z => k z.1)
    (x := fun z => (x z.1).key.2.get z.2) (hg.liftFin n) p.entries
  have q := p.map (g := fun _ => arg) (B := fun i => Tuple (k i) (u i))
    (fun i => rename (g i)) e
  exact writePair ((hr.apply (j := fun i => (x i).key.1) m).put.append q) b

theorem translate {X : ∀ i, Data (c i) (k i) (u i)}
    (hr : Scan.Table Γ r) (hg : Scan.Table Γ g) (h : Given Γ X) :
    Given Γ (fun i => (X i).map (Weighted.map (change (r i) (g i)))) := by
  let n i := (X i).length
  have e := changed_word (Γ := Γ.bindFin n) (k := fun z => k z.1)
    (x := fun z => (X z.1).get z.2) (hr.liftFin n) (hg.liftFin n) h.entries
  exact h.map (B := fun i => Weighted (Raw (c i) (k i) (u i)))
    (g := fun _ => word raw) (fun i => Weighted.map (change (r i) (g i))) e

namespace Request.Coset

def output (b : Coset) (S : CoprimeSolver) :=
  Solvable.reply (MonoidHom.id _) (b.solve S).answer

theorem normalize_word : Transform input (fun b => b.normalized.input) := by
  intro α Γ f w
  obtain ⟨a,r⟩ := readPair w
  obtain ⟨g,m⟩ := readPair (readPair r).2
  have q := visible (x := fun i => (f i).q) a
  exact Visible.write (x := fun i => (f i).normalized)
    ⟨q.group,q.size,q.marks,q.width,q.letters,q.markers,q.left,
      translate (g := fun i => (f i).letters) (r := fun i => (f i).markers) m g q.right⟩

theorem routine {d : ℕ} {S : CoprimeSolver}
    (h : Routine (d+1) Request.t Request.input (fun q => q.output S)) :
    Routine d (fun b => b.q.t) input (fun b => b.output S) := by
  refine restore (ι := Coset) (x := input) (y := fun b => b.normalized.input) (k := d)
    (t := fun b => b.q.t) (G := fun b => b.q.G) (v := fun b => b.q.v)
    (fun b => b.q.D.embedding) z (fun b => (b.normalized.solve S).answer)
    (h.pull normalized) normalize_word ?_ ?_
  · intro α Γ f w
    exact (visible (x := fun i => (f i).q) (readPair w).1).group.degree
  · intro α Γ f w
    exact (readPair (readPair w).2).1

end Request.Coset

end GIE.Tuples
