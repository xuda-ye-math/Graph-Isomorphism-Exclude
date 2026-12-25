module

public import GIMachine.First.Factor.Columns

@[expose] public section

/-!
# Switching between paired and disjoint-union encodings
-/

namespace GI.RAM.First.Factor

open Formula GI.Tables Atom

variable {α : Type} {Γ : Context α} {s b : α → ℕ}
    {p : ∀ a, Column (s a) (b a)} {xs : ∀ a, Columns (s a) (b a)}

def Packed (Γ : Context α) {s b : α → ℕ} (xs : ∀ a, Columns (s a) (b a)) :=
  Image.PermList Γ (fun a => (xs a).map (encodeColumn (s a) (b a)))

theorem pack (hs : Num Γ s) (hb : Num Γ b) (hp : Scan.Record Γ p) :
    Scan.Table Γ (fun a => encodeColumn (s a) (b a) (p a)) :=
  Pointwise.join_table hs hb hp.left hp.right (fun _ => left _) (fun _ => right _)

theorem unpack (hs : Num Γ s) (hb : Num Γ b)
    (hp : Scan.Table Γ (fun a => encodeColumn (s a) (b a) (p a))) : Scan.Record Γ p := by
  refine ⟨Pointwise.left_table (m := b) hs hp (fun _ => left _),?_⟩
  have index : Num (Γ.bindFin b) (fun z => (Fin.natAdd (s z.1) z.2).val) :=
    (hs.liftFin b).add (Num.finIndex Γ b)
  have h := (hp.liftFin b).apply (j := fun z => Fin.natAdd (s z.1) z.2) index
  apply Scan.table hb
  apply (h.sub (hs.liftFin b)).congr
  intro z
  simp only [right,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem pack_list (hs : Num Γ s) (hb : Num Γ b) (hx : Scan.Batch Γ xs) : Packed Γ xs := by
  let k := fun a => (xs a).length
  apply Probe.mapTables (l := xs) (fun a => encodeColumn (s a) (b a)) hx.count
  exact pack (hs.liftFin k) (hb.liftFin k) (hx.entries hs hb)

private theorem unpackVia (u : ∀ s b, Column s b →* Faithful.Perm (s + b))
    (hs : Num Γ s) (hb : Num Γ b) (hx : Image.PermList Γ (fun a => (xs a).map (u (s a) (b a))))
    (read : ∀ {β : Type} {Δ : Context β} {r t : β → ℕ} {z : ∀ a, Column (r a) (t a)},
      Num Δ r → Num Δ t → Scan.Table Δ (fun a => u (r a) (t a) (z a)) →
        Scan.Record Δ z) : Scan.Batch Γ xs := by
  let k := fun a => (xs a).length
  have count := Probe.count (l := xs) (f := fun a => u (s a) (b a)) hx
  have each := Probe.entries (l := xs) (f := fun a => u (s a) (b a)) hx (hs.add hb)
  have r := read (z := fun w : Σ a, Fin (k a) => (xs w.1).get w.2) (hs.liftFin k) (hb.liftFin k) each
  exact count.put.append (Restrict.flatMap_word (l := xs)
    (f := fun a => (Packet.columnCodec (s a) (b a)).put) count r.word)

theorem unpack_list (hs : Num Γ s) (hb : Num Γ b) (hx : Packed Γ xs) : Scan.Batch Γ xs :=
  unpackVia encodeColumn hs hb hx @unpack

theorem Packed.liftFin (hx : Packed Γ xs) (k : α → ℕ) :
    Packed (Γ.bindFin k) (fun z => xs z.1) :=
  Image.PermList.liftFin hx k

theorem Packed.append {ys : ∀ a, Columns (s a) (b a)}
    (hx : Packed Γ xs) (hy : Packed Γ ys) : Packed Γ (fun a => xs a ++ ys a) :=
  Word.congr (Image.PermList.append hx hy) (fun a => by simp only [List.map_append])

theorem Packed.compressed (hx : Packed Γ xs) (hs : Num Γ s) (hb : Num Γ b) :
    Packed Γ (fun a => compressGenerators (xs a)) := by
  apply Word.congr (Image.PermList.compressed hx (hs.add hb))
  intro a
  exact congrArg (Codec.permutation _).list.put (Window.compress_map
    (encodeColumn (s a) (b a)) (view (s a) (b a)).faithful groupMember_spec groupMember_spec (xs a))

end GI.RAM.First.Factor
