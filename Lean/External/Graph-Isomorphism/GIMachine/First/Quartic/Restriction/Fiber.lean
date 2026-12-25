module

public import GIMachine.First.Quartic.Restriction.Representatives

@[expose] public section

/-!
# Restricting a rectangle to two fibers

The procedure filters the rows and columns independently and copies the
retained cells from their original positions. It never tests the identity
of a semantic row index.
-/

namespace GI.RAM.First.Quartic.Restriction

open GI.Tables GI.Tables.Label
open GI.Faithful (Numbered Perm)

variable {H I J : Type} [Group H] {d p n m : ℕ} (R : Numbered d p H)
    (L : Side H I) (B : Side H J) (c : Grid H I J)

def records (w : I → Bits) := Codec.nat.put L.rows.length ++ L.rows.flatMap w

theorem side_records :
    side R L = records L (fun i => (Codec.permutation p).put (R.action (L.label i))) := by
  simp only [side, records,Codec.list,List.length_map,List.flatMap_map]

theorem matrix_records :
    matrix R L B c = records L (fun i => records B (fun j => cell R (c i j))) := by
  simp only [matrix, records,cell,Codec.list,List.length_map,List.flatMap_map]

section

open Formula

variable {α : Type} {Γ : Context α} {H I J : α → Type} [∀ a, Group (H a)]
    {d p : α → ℕ} {R : ∀ a, Numbered (d a) (p a) (H a)}
    {L : ∀ a, Side (H a) (I a)} {B : ∀ a, Side (H a) (J a)}
    {c : ∀ a, Grid (H a) (I a) (J a)}

variable {N : ∀ a, Subgroup (H a)} {n : ∀ a, Name (N a)}

variable [∀ a, DecidablePred (· ∈ N a)] {x : ∀ a, I a} {y : ∀ a, J a}

theorem fiber_records (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (hl : Word Γ (fun a => side (R a) (L a)))
    (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a))))
    {w : ∀ a, I a → Bits}
    (hw : Word (Γ.bindFin fun a => (L a).rows.length)
      (fun z => w z.1 ((L z.1).rows.get z.2))) :
    Word Γ (fun a => records ((L a).fiber (N a) (x a)) (w a)) := by
  let k := fun a => (L a).rows.length
  have ht := test_num (Γ := Γ.bindFin k) (H := fun z => H z.1)
    (I := fun z => I z.1) (L := fun z => L z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1)
    (x := fun z => x z.1) (y := fun z => (L z.1).rows.get z.2)
    (hp.liftFin k) (hn.liftFin k) (hx.liftFin k) (side_entries hl hp)
  exact Atom.Pointwise.select (l := fun a => (L a).rows)
    (fun a => (L a).test (N a) (x a)) w (side_count hl) ht hw

theorem fiber_side (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (hl : Word Γ (fun a => side (R a) (L a)))
    (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a)))) :
    Word Γ (fun a => side (R a) ((L a).fiber (N a) (x a))) :=
  (fiber_records (x := x) (n := n) hp hn hl hx (w := fun a i =>
    (Codec.permutation (p a)).put ((R a).action ((L a).label i))) (side_entries hl hp)).congr
      fun _ => (side_records ..).symm

theorem fiber_matrix (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (hl : Word Γ (fun a => side (R a) (L a))) (hb : Word Γ (fun a => side (R a) (B a)))
    (hc : Word Γ (fun a => matrix (R a) (L a) (B a) (c a)))
    (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a))))
    (hy : Scan.Table Γ (fun a => (R a).action ((B a).label (y a)))) :
    Word Γ (fun a =>
      matrix (R a) ((L a).fiber (N a) (x a)) ((B a).fiber (N a) (y a)) (c a)) := by
  let k := fun a => (L a).rows.length
  let t := fun z : Σ a, Fin (k a) => (B z.1).rows.length
  let Δ := Γ.bindFin k
  let entry := fun a i j => cell (R a) (c a i j)
  let row := fun a i => records ((B a).fiber (N a) (y a)) (entry a i)
  have he := cell_word (Γ := Δ.bindFin t) (H := fun z => H z.1.1)
    (I := fun z => I z.1.1) (L := fun z => L z.1.1)
    (J := fun z => J z.1.1) (B := fun z => B z.1.1)
    (d := fun z => d z.1.1) (p := fun z => p z.1.1)
    (R := fun z => R z.1.1) (c := fun z => c z.1.1)
    (i := fun z => z.1.2) (j := fun z => z.2)
    ((hp.liftFin k).liftFin t) (((side_count hb).liftFin k).liftFin t)
    ((hc.liftFin k).liftFin t) ((Num.finIndex Γ k).liftFin t) (Num.finIndex Δ t)
  have hr := fiber_records (Γ := Δ) (H := fun z => H z.1)
    (I := fun z => J z.1) (L := fun z => B z.1)
    (d := fun z => d z.1) (p := fun z => p z.1) (R := fun z => R z.1)
    (N := fun z => N z.1) (n := fun z => n z.1) (x := fun z => y z.1)
    (w := fun z => entry z.1 ((L z.1).rows.get z.2))
    (hp.liftFin k) (hn.liftFin k) (hb.liftFin k) (hy.liftFin k) he
  exact (fiber_records (x := x) (n := n) hp hn hl hx (w := row) hr).congr
    fun _ => (matrix_records ..).symm

theorem fiber_rect (hp : Num Γ p) (hn : Word Γ (fun a => perms (R a) (n a).gens))
    (h : Word Γ (fun a => rect (R a) (L a) (B a) (c a)))
    (hx : Scan.Table Γ (fun a => (R a).action ((L a).label (x a))))
    (hy : Scan.Table Γ (fun a => (R a).action ((B a).label (y a)))) :
    Word Γ (fun a =>
      rect (R a) ((L a).fiber (N a) (x a)) ((B a).fiber (N a) (y a)) (c a)) := by
  obtain ⟨hl,hb,hc⟩ := read_rect h
  exact make_rect (fiber_side (n := n) (x := x) hp hn hl hx)
    (fiber_side (n := n) (x := y) hp hn hb hy)
    (fiber_matrix (n := n) (x := x) (y := y) hp hn hl hb hc hx hy)

end

end GI.RAM.First.Quartic.Restriction
