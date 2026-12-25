module

public import GIMachine.First.Affine.Transversal.Job
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Reading and writing paired generator lists

The two projections always refer to the same group element. The left
one is faithful and the right one records the current row action.
-/

namespace GI.RAM.First.Affine.Transversal

open Formula Image

variable {α β : Type} {Γ : Context α} {Δ : Context β} {z : α → Job}
    {l : ∀ a, List (z a).H}

theorem Data.pull (h : Data Γ z) (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i b, Δ.val (r i) b = Γ.val i (e b)) :
    Data Δ (fun b => z (e b)) :=
  ⟨h.size.pull e r he, h.rows.pull e r he, h.limit.pull e r he,
    Word.pull h.low e r he, Word.pull h.high e r he, Word.pull h.ambient e r he⟩

theorem Data.liftFin (h : Data Γ z) (n : α → ℕ) :
    Data (Γ.bindFin n) (fun b => z b.1) :=
  h.pull Sigma.fst some (fun _ _ => rfl)

theorem count (hl : Columns Γ z l) : Num Γ (fun a => (l a).length) :=
  hl.count.congr (fun _ => List.length_map _)

theorem entry (h : Data Γ z) (hl : Columns Γ z l) {i : ∀ a, Fin (l a).length}
    (hi : Num Γ (fun a => (i a).val)) :
    Scan.Record Γ (fun a => (z a).col ((l a).get (i a))) := by
  let j := fun a => (i a).cast (List.length_map (f := (z a).col)).symm
  have he := hl.get h.size h.rows (i := j) hi
  constructor
  · apply Word.congr he.left
    intro a
    simp [j]
  · apply Word.congr he.right
    intro a
    simp [j]

theorem entries (h : Data Γ z) (hl : Columns Γ z l) :
    Scan.Record (Γ.bindFin fun a => (l a).length)
      (fun b => (z b.1).col ((l b.1).get b.2)) := by
  let m := fun a => (l a).length
  exact entry (Γ := Γ.bindFin m) (z := fun b => z b.1) (l := fun b => l b.1)
    (h.liftFin m) (Scan.Batch.liftFin hl m)
    (i := Sigma.snd) (Num.finIndex Γ m)

theorem left (h : Data Γ z) (hl : Columns Γ z l) : TablesOf Γ z l :=
  Atom.Probe.mapTables (l := l) (fun a => (z a).v) (count hl) (entries h hl).left

theorem right (h : Data Γ z) (hl : Columns Γ z l) :
    PermList Γ (fun a => (l a).map (z a).ρ.toPerm) :=
  Atom.Probe.mapTables (l := l) (fun a => (z a).ρ.toPerm) (count hl) (entries h hl).right

theorem expanded (h : Data Γ z) (hl : Columns Γ z l) :
    Columns Γ z (fun a => Sift.expand (z a).A.upper (l a)) := by
  apply Word.congr (hl.expanded h.high h.size h.rows)
  intro a
  simp only [Sift.expand, Sift.letters, List.map_append, List.map_flatMap,
    List.flatMap_map, List.map_map, Function.comp_def, map_inv, map_mul]

theorem paired {n : α → ℕ} (σ : ∀ a, RightAction (z a).H (Fin (n a)))
    (h : Data Γ z) (ht : PermList Γ (fun a => (z a).gens.map (σ a).toPerm))
    (hn : Num Γ n) :
    Scan.Batch Γ (fun a => (z a).gens.map ((z a).v.prod (σ a).toPerm)) := by
  let l := fun a => (z a).gens
  let c := fun a g => (Tables.Packet.columnCodec (z a).s (n a)).put
    (((z a).v.prod (σ a).toPerm) g)
  have ht' := Atom.Probe.entries (l := l) (f := fun a => (σ a).toPerm) ht hn
  have each := Word.append (entries h h.ambient).left ht'
  have size := count h.ambient
  apply (size.put.append (Restrict.flatMap_word (l := l) (f := c) size each)).congr
  intro a
  change _ = Codec.nat.put ((l a).map _).length ++ ((l a).map _).flatMap _
  rw [List.length_map, List.flatMap_map]

end GI.RAM.First.Affine.Transversal
