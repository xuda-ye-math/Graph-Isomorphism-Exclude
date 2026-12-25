module

public import Isomorphism.First.Caller.Layer.Cell
public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Size of every intermediate hierarchy packet

The original input bounds both action dimensions and the number of
columns. Intermediate matrices need only the compactness invariant.
The estimates do not assume that any entries are reachable.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables

variable {d n m N : ℕ} (w : Payload) (h : GammaHat d w.baseGroup)
    (hf : w.FaithfulFirst) {ρ : RightAction w.baseGroup (Fin n)}
    {σ : RightAction w.baseGroup (Fin m)} (p : Layer ρ σ) (c : Cells w.baseGroup n)

theorem dimension_bounds (hN : (Orbits.bits w h hf).length+16 ≤ N) :
    16 ≤ N ∧ w.p+1 ≤ N ∧ (w.firstTable h hf).rows+1 ≤ N ∧
      (w.firstBase h hf).gens.length ≤ N := by
  have hl := Orbits.bits_lower (w := w) (h := h) (hf := hf)
  have hg := Tables.Input.gens_le (w.firstBase h hf) (w.firstTable h hf)
  rw [Tables.Input.measure,Nat.add_comm] at hg
  exact ⟨by omega,by omega,by omega,hg.trans hN⟩

theorem packet_length (ρ : RightAction w.baseGroup (Fin n))
    (hn : n ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    (hN : (Orbits.bits w h hf).length+16 ≤ N) :
    (packet (w.firstBase h hf) ρ c).encode.length + 16 ≤ N^14 := by
  obtain ⟨h₀,hp,ht,hg⟩ := dimension_bounds w h hf hN
  rw [Nat.add_comm]
  apply Size.packet _ h₀ hp (show n+1 ≤ N by omega)
  · change (columns _ _).length ≤ _
    rw [columns,List.length_map]
    exact hg
  intro i j b hb
  change ((c i j).map (GeneratorCoset.project _)) = some b at hb
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (a.generators.map _).length ≤ _
  rw [List.length_map]
  exact Size.up (by omega) ((hs i j a ha).trans (Nat.pow_le_pow_left
    (show w.p ≤ N by omega) 2)) (by decide)

theorem header_length (σ : RightAction w.baseGroup (Fin m))
    (hm : m ≤ (w.firstTable h hf).rows) (hN : (Orbits.bits w h hf).length+16 ≤ N) :
    (header (w.firstBase h hf) σ).length ≤ N^7 := by
  obtain ⟨h₀,hp,ht,hg⟩ := dimension_bounds w h hf hN
  have he : 2 ≤ N := by omega
  have hm' : m+1 ≤ N := by omega
  have hc := Size.columns he hp hm' (columns (w.firstBase h hf) σ)
    (by rw [columns,List.length_map]; exact hg)
  change (Codec.nat.put w.p ++ (Codec.nat.put m ++
    (Packet.columnCodec w.p m).list.put (columns (w.firstBase h hf) σ))).length ≤ _
  rw [List.length_append,List.length_append,Codec.nat_length,Codec.nat_length]
  exact Size.plus he (Size.one hp) (Size.plus he (Size.one hm') hc)

theorem legend_length (hn : n+1 ≤ N) (hN : 2 ≤ N) : (legend p).length ≤ N^4 := by
  have ht := p.parent_count
  have hl := Size.vector Codec.nat (fun i => (p.parent i).val) hN (by omega)
    (by decide : 1 ≤ 1) (fun i => by rw [Codec.nat_length]; exact Size.one (by omega))
  rw [legend,List.length_append,Codec.nat_length]
  exact Size.plus hN (Size.one (show m+1 ≤ N by omega)) hl

theorem context_length (hn : n ≤ (w.firstTable h hf).rows) (hs : SmallCells w.p c)
    (hN : (Orbits.bits w h hf).length+16 ≤ N) :
    (context (w.firstBase h hf) p c).length + 16 ≤ N^16 := by
  obtain ⟨h₀,_,ht,_⟩ := dimension_bounds w h hf hN
  have he : 2 ≤ N := by omega
  have hh := header_length w h hf σ (p.parent_count.trans hn) hN
  have hl := legend_length w p (by omega : n+1 ≤ N) he
  have hc := packet_length w h hf c ρ hn hs hN
  rw [context,source,List.length_append,List.length_append,Nat.add_assoc,Nat.add_assoc]
  exact Size.plus he hh (Size.plus he hl hc)

end GI.Graph.FirstPlans.Frame.Layers
