module

public import GIReduce.Table.One.Request
public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Bit lengths for one intersection

The table measure pays for every generator list, including those in the
selected matching. The request bound counts the auxiliary factor header,
all local permutations, outer permutations, both representatives and the
base list, even when that list is empty.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} (R : Numbered d s G)

namespace Size

theorem vector_at {α : Type} {n : ℕ} (c : Codec α) (f : Fin n → α) (i : Fin n) :
    (c.put (f i)).length ≤ ((c.vector n).put f).length := by
  change _ ≤ (c.list.put (List.ofFn f)).length
  rw [Codec.list, List.length_append, List.length_flatMap]
  apply le_trans _ (Nat.le_add_left _ _)
  exact List.le_sum_of_mem
    (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)

theorem matrix_at {n : ℕ} (m : Matrix s n) (i j : Fin n) :
    ((Payload.cosetCodec s).option.put (m i j)).length ≤
      ((Packet.matrixCodec s n).put m).length :=
  le_trans (vector_at _ _ j) (vector_at ((Payload.cosetCodec s).option.vector n) m i)

theorem entry {n : ℕ} (m : Matrix s n) (i j : Fin n) (c : GeneratorCoset (Perm s))
    (h : m i j = some c) :
    c.generators.length ≤ ((Packet.matrixCodec s n).put m).length := by
  apply le_trans _ (matrix_at m i j)
  rw [h]
  change _ ≤ (true :: ((Codec.permutation s).list.put c.generators ++
    (Codec.permutation s).put c.rep)).length
  simp only [List.length_cons, List.length_append, Codec.list, Codec.nat_length]
  omega

open Faithful.Packet

variable {q N : ℕ}

theorem row (hN : 2 ≤ N) (hs : s + 1 ≤ N) (hq : q + 1 ≤ N) (r : Row s q) :
    ((rowCodec s q).put r).length ≤ N ^ 5 := by
  rw [rowCodec, Codec.pair, List.length_append]
  exact plus hN (vector (m := 2) _ _ hN (by omega) (by decide)
    (fun _ => permutation hs _)) (permutation hq r.2)

theorem rows (hN : 2 ≤ N) (hs : s + 1 ≤ N) (hq : q + 1 ≤ N) (r : Faithful.Rows s q)
    (hr : r.1.length ≤ N ^ 3) :
    ((rowsCodec s q).put r).length ≤ N ^ 10 := by
  simp only [rowsCodec, Codec.pair, List.length_append]
  exact plus hN (list (m := 5) _ _ hN hr (by decide) (fun _ _ => row hN hs hq _))
    (row hN hs hq _)

theorem groups (hN : 2 ≤ N) (hs : s + 1 ≤ N)
    (g : List (Perm s) × List (Perm s) × List (Perm s))
    (h₁ : g.1.length ≤ N) (h₂ : g.2.1.length ≤ N) (h₃ : g.2.2.length ≤ N) :
    ((groupsCodec s).put g).length ≤ N ^ 6 := by
  have hl (l : List (Perm s)) (h : l.length ≤ N) :
      ((Codec.permutation s).list.put l).length ≤ N ^ 4 :=
    list (m := 2) _ _ hN (one h) (by decide) (fun _ _ => permutation hs _)
  simp only [groupsCodec, Codec.pair, List.length_append]
  exact plus hN (hl _ h₁) (add hN (hl _ h₂) (hl _ h₃))

theorem intersection (p : Faithful.Packet) (h : 16 ≤ N)
    (hs : p.degree + 1 ≤ N) (hq : p.blocks + 1 ≤ N)
    (h₁ : p.groups.1.length ≤ N) (h₂ : p.groups.2.1.length ≤ N) (h₃ : p.groups.2.2.length ≤ N)
    (hl : p.cosets.1.1.length ≤ N ^ 3) (hr : p.cosets.2.1.length ≤ N ^ 3) :
    16 + p.encode.length ≤ N ^ 13 := by
  have hN : 2 ≤ N := by omega
  have hg := groups hN hs p.groups h₁ h₂ h₃
  have hc := add hN (rows hN hs hq _ hl) (rows hN hs hq _ hr)
  have hh := plus hN (add hN (one h) (one hs)) (one hq)
  simp only [Faithful.Packet.encode, bodyCodec, Codec.pair, List.length_append, Codec.nat_length]
  rw [← Nat.add_assoc (p.degree + 1), ← Nat.add_assoc 16, ← Nat.add_assoc 16]
  exact plus hN hh (plus hN hg hc)

end Size

theorem Input.cell_length (t : Input G) (i j : Fin t.rows) (c : GeneratorCoset G)
    (h : t.cell i j = some c) : c.generators.length ≤ t.measure R := by
  have he : (t.packet R).body.2 i j = some (c.project R.action) := by
    change (t.cell i j).map _ = _
    rw [h]
    rfl
  have hc := Size.entry _ i j _ he
  simp only [Input.packet, GeneratorCoset.project, List.length_map] at hc
  apply le_trans hc
  simp only [Input.measure, Input.packet, Packet.encode, Packet.codec, Codec.pair, List.length_append]
  omega

theorem WreathRequest.size (w : WreathRequest d G) {N : ℕ} (hn : 16 ≤ N)
    (hs : s + 1 ≤ N) (hq : w.q + 1 ≤ N) (hg : R.gens.length ≤ N)
    (hl : w.left.generators.length ≤ N ^ 3) (hr : w.right.generators.length ≤ N ^ 3) :
    w.measure R ≤ N ^ 13 := by
  apply Size.intersection _ hn hs hq _ (Nat.zero_le _) (Nat.zero_le _)
  · simpa only [packet, rows, List.length_map] using hl
  · simpa only [packet, rows, List.length_map] using hr
  · simpa only [packet, List.length_map] using hg

namespace Input.Assignment

variable {t : Input G} (a : t.Assignment) (hp : 1 ≤ t.rows) (hd : t.rows ≤ d)

theorem generators_bound : a.generators.length ≤ t.measure R ^ 3 := by
  have hn := t.min_measure R
  have ht := t.header R
  have h := Size.one (show t.rows ≤ t.measure R by omega)
  apply le_trans (a.generators_length _ (fun i => t.cell_length R _ _ _ (a.matched_eq i)))
  exact Size.mul h (Size.add (by omega) (Size.one le_rfl) h)

theorem size : (a.request R hp hd).overBase.measure R ≤ t.measure R ^ 13 := by
  have hn := t.min_measure R
  have ht := t.header R
  have hl := a.generators_bound R
  have hr := Size.up (show 2 ≤ t.measure R by omega) (Size.one (t.gens_le R)) (by decide : 1 ≤ 3)
  apply WreathRequest.size _ _ hn
  · change s + 0 + 1 ≤ _
    omega
  · change t.rows + 1 ≤ _
    omega
  · rw [WreathRequest.overBase_gens]
    exact t.gens_le R
  · simpa only [WreathRequest.overBase, request, Grid.Assignment.coset, GeneratorCoset.project,
      List.length_map] using hl
  · simpa only [WreathRequest.overBase, request, whole, GeneratorCoset.project,
      List.length_map] using hr

end Input.Assignment

end GI.Tables
