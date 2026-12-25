module

public import GIReduce.Table.Encoding

@[expose] public section

/-!
# Size of the complete string table

The generator list in each nonempty entry comes from one Schreier list.
The bound includes both permutation columns, the matrix of all pairs,
option tags, unary length headers, and representatives.
-/

namespace GI.Tables

open GI.Faithful

namespace Size

variable {s x N : ℕ}

theorem columns (hN : 2 ≤ N) (hs : s + 1 ≤ N) (hx : x + 1 ≤ N)
    (c : Columns s x) (hc : c.length ≤ N) :
    ((Packet.columnCodec s x).list.put c).length ≤ N ^ 5 := by
  apply list (m := 3) _ _ hN (one hc) (by decide)
  intro g _
  rw [Packet.columnCodec, Codec.pair, List.length_append]
  exact add hN (permutation hs g.1) (permutation hx g.2)

theorem cell (hN : 2 ≤ N) (hs : s + 1 ≤ N) (a : Option (GeneratorCoset (Perm s)))
    (h : ∀ b, a = some b → b.generators.length ≤ N ^ 3) :
    ((Payload.cosetCodec s).option.put a).length ≤ N ^ 8 := by
  cases a with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some b =>
    have hg := list (Codec.permutation s) b.generators hN (h b rfl) (by decide : 1 ≤ 2)
      (fun _ _ => permutation hs _)
    change (true :: ((Codec.permutation s).list.put b.generators ++
      (Codec.permutation s).put b.rep)).length ≤ _
    rw [List.length_cons, List.length_append]
    exact add hN (plus hN hg (permutation hs _)) (Nat.one_le_pow _ _ (by omega))

theorem matrix (hN : 2 ≤ N) (hs : s + 1 ≤ N) (hx : x ≤ N)
    (m : Matrix s x) (h : ∀ i j b, m i j = some b → b.generators.length ≤ N ^ 3) :
    ((Packet.matrixCodec s x).put m).length ≤ N ^ 12 := by
  apply vector (m := 10) _ _ hN hx (by decide)
  intro i
  apply vector (m := 8) _ _ hN hx (by decide)
  exact fun j => cell hN hs _ (h i j)

theorem packet (p : Packet) (h : 16 ≤ N) (hs : p.degree + 1 ≤ N)
    (hx : p.rows + 1 ≤ N) (hc : p.body.1.length ≤ N)
    (hm : ∀ i j b, p.body.2 i j = some b → b.generators.length ≤ N ^ 3) :
    16 + p.encode.length ≤ N ^ 14 := by
  have hN : 2 ≤ N := by omega
  have ht := columns hN hs hx _ hc
  have he := matrix hN hs (by omega) _ hm
  have hb := plus hN ht he
  have hh := plus hN (add hN (one h) (one hs)) (one hx)
  simp only [Packet.encode, Packet.codec, Codec.pair, List.length_append, Codec.nat_length]
  rw [← Nat.add_assoc (p.degree + 1), ← Nat.add_assoc 16, ← Nat.add_assoc 16]
  exact plus hN hh hb

end Size

variable {G : Type} [Group G] {d s x N : ℕ} (R : Numbered d s G) (ρ : RightAction G (Fin x))

theorem string_size (a b : Fin x → ℕ) (h : 16 ≤ N)
    (hs : s + 1 ≤ N) (hx : x + 1 ≤ N) (hg : R.gens.length ≤ N) :
    (string R ρ a b).measure R ≤ N ^ 14 := by
  apply Size.packet _ h hs hx
  · simpa only [Input.packet, List.length_map] using hg
  intro i j c hc
  change ((stringEntry R ρ a b i j).map (GeneratorCoset.project R.action)) = some c at hc
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hc
  change (z.generators.map R.action).length ≤ _
  rw [List.length_map]
  apply le_trans (stringEntry_length _ _ _ _ _ _ hz)
  exact Size.mul (Size.one (by omega : x ≤ N))
    (Size.mul (Size.one (by omega : 2 ≤ N)) (Size.one hg))

end GI.Tables
