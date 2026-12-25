module

public import GIE.Tuples.Records
public import GIE.Nested.Read

@[expose] public section

/-! # The tuple procedure visits written letters only -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

def letter (x : Fin u) := Codec.nat.put x.val
def arg (x : Tuple k u) := records letter x.val
def raw (x : Raw c k u) := Codec.nat.put x.1.val ++ records arg x.2

variable {α : Type} {Γ : Context α} {u k c : α → ℕ}

theorem expand_word {g : ∀ i, Perm (Fin (u i))} (hu : Num Γ u)
    (hk : Num Γ k) (hg : Scan.Table Γ g) : Scan.Table Γ (fun i => expand (k i) (g i)) := by
  let m i := k i * u i
  apply Scan.table (hk.mul hu)
  obtain ⟨d,r⟩ := digits (m := fun z => k z.1) (j := Sigma.snd)
    (hu.liftFin m) (Num.finIndex Γ m)
  have y := (hg.liftFin m).apply (j := fun z => z.2.modNat) r
  exact y.add ((hu.liftFin m).mul d)

theorem letter_num {a : ∀ i, Fin (u i)} (h : Word Γ (fun i => letter (a i))) :
    Num Γ (fun i => (a i).val) := by
  apply h.headField.congr
  intro i
  simpa only [letter,List.append_nil] using field_zero (a i).val []

theorem tuple_word {x : ∀ i, Tuple (k i) (u i)} (hu : Num Γ u) (hk : Num Γ k)
    (h : Word Γ (fun i => arg (x i))) : SetWord Γ (fun i => encode (x i)) := by
  let m i := k i * u i
  have hx : Wire.Records Γ (fun _ => letter) (fun i => (x i).val) := h
  let b := fun z : Σ i, Fin (m i) => (x z.1).val.length
  have v := letter_num (a := fun z : Σ y, Fin (b y) => (x z.1.1).val.get z.2)
    (hx.liftFin m).entries
  have w := v.add (((hu.liftFin m).liftFin b).mul (Num.finIndex (Γ.bindFin m) b))
  have e := bit_eq_num w ((Num.finIndex Γ m).liftFin b)
  apply SetWord.make (hk.mul hu)
  apply (bit_exists (Γ := Γ.bindFin m) (n := b) (q := fun z j => (slots (x z.1) j).val = z.2.val)
    (hx.count.liftFin m) e).congr
  intro z
  simp [encode,Fin.val_inj]
  rfl

abbrev Given (Γ : Context α) {u k c : α → ℕ} (X : ∀ i, Data (c i) (k i) (u i)) :=
  Wire.Records Γ (fun _ => word raw) X

theorem one {x : ∀ i, Weighted (Raw (c i) (k i) (u i))}
    (hu : Num Γ u) (hk : Num Γ k) (hc : Num Γ c)
    (h : Word Γ (fun i => word raw (x i))) :
    Word Γ (fun i => word Nested.rawWord (Weighted.map flatten (x i))) := by
  let n i := (x i).key.2.length
  obtain ⟨w,b⟩ := readPair h
  obtain ⟨r,v⟩ := readNat w
  have p : Wire.Records Γ (fun _ => arg) (fun i => (x i).key.2) := v
  have e := tuple_word (Γ := Γ.bindFin n) (u := fun z => u z.1) (k := fun z => k z.1)
    (x := fun z => (x z.1).key.2.get z.2) (hu.liftFin n) (hk.liftFin n) p.entries
  have q := p.map (g := fun _ => roster) (B := fun z => Name (k z * u z))
    (fun _ => encode) e
  have s := single (x := fun i => (x i).key.1) hc r
  exact writePair (writePair s q) b

theorem lower_word {X : ∀ i, Data (c i) (k i) (u i)}
    (hu : Num Γ u) (hk : Num Γ k) (hc : Num Γ c) (h : Given Γ X) :
    Nested.Given Γ (fun i => lower (X i)) := by
  let m i := (X i).length
  have e := one (Γ := Γ.bindFin m) (u := fun z => u z.1) (k := fun z => k z.1)
    (c := fun z => c z.1) (x := fun z => (X z.1).get z.2)
    (hu.liftFin m) (hk.liftFin m) (hc.liftFin m) h.entries
  exact h.map (B := fun i => Weighted (Nested.Raw (c i) (k i*u i)))
    (g := fun _ => word Nested.rawWord) (fun _ => Weighted.map flatten) e

end GIE.Tuples
