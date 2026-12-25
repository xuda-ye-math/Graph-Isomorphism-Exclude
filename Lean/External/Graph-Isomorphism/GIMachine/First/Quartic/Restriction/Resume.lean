module

public import GIMachine.First.Quartic.Restriction.Group
public import GIMachine.First.Quartic.Restriction.Unpack

@[expose] public section

/-!
# Reconstructing a rectangular table from a batch of responses

The two dimension headers are recovered from their own sides. A batch
with no replies can still encode a positive number of empty rows.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

omit [∀ a, Group (H a)] in
theorem records_word {w : ∀ a, I a → Bits}
    (hl : Num Γ (fun a => (L a).rows.length))
    (hw : Word (Γ.bindFin fun a => (L a).rows.length)
      (fun z => w z.1 ((L z.1).rows.get z.2))) :
    Word Γ (fun a => records (L a) (w a)) :=
  hl.put.append (Restrict.flatMap_word (l := fun a => (L a).rows) (f := w) hl hw)

theorem responses_matrix (hl : Num Γ (fun a => (L a).rows.length))
    (hb : Num Γ (fun a => (B a).rows.length))
    (h : Word Γ (fun a => responses (R a) (L a) (B a) (c a))) :
    Word Γ (fun a => matrix (R a) (L a) (B a) (c a)) := by
  let k := fun a => (L a).rows.length
  let t := fun z : Σ a, Fin (k a) => (B z.1).rows.length
  let Δ := Γ.bindFin k
  let entry := fun a i j => cell (R a) (c a i j)
  have he := unpack_word (Γ := Δ.bindFin t) (I := fun z => I z.1.1) (J := fun z => J z.1.1)
    (l := fun z => (L z.1.1).rows) (b := fun z => (B z.1.1).rows) (f := fun z => entry z.1.1)
    (i := fun z => z.1.2) (j := fun z => z.2)
    ((h.liftFin k).liftFin t) ((hb.liftFin k).liftFin t)
    ((Num.finIndex Γ k).liftFin t) (Num.finIndex Δ t)
  have hr := records_word (Γ := Δ) (H := fun z => H z.1)
    (I := fun z => J z.1) (L := fun z => B z.1)
    (w := fun z => entry z.1 ((L z.1).rows.get z.2)) (hb.liftFin k) he
  exact (records_word (L := L) (w := fun a i => records (B a) (entry a i)) hl hr).congr
    fun _ => (matrix_records ..).symm

theorem responses_rect (hl : Word Γ (fun a => side (R a) (L a)))
    (hb : Word Γ (fun a => side (R a) (B a)))
    (h : Word Γ (fun a => responses (R a) (L a) (B a) (c a))) :
    Word Γ (fun a => rect (R a) (L a) (B a) (c a)) :=
  make_rect hl hb (responses_matrix (side_count hl) (side_count hb) h)

variable {N : ∀ a, Subgroup (H a)} {n : ∀ a, Name (N a)}

theorem group_resume [∀ a, DecidablePred (· ∈ N a)] {c' : ∀ a, Grid (H a) (I a) (J a)}
    (h : Word Γ (fun a => First.Labels.pair (groupInput (R a) (L a) (B a) (c a) (n a))
      (responses (R a) ((L a).groups (N a)) ((B a).groups (N a)) (c' a)))) :
    Word Γ (fun a => rect (R a) ((L a).groups (N a)) ((B a).groups (N a)) (c' a)) := by
  obtain ⟨h0,h1⟩ := First.Labels.readPair h
  obtain ⟨hp,hn,hr⟩ := read_group h0
  obtain ⟨hl,hb,_⟩ := read_rect hr
  exact responses_rect (groups_word (n := n) hp hn hl) (groups_word (n := n) hp hn hb) h1

end GI.RAM.First.Quartic.Restriction
