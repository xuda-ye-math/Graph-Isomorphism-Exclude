module

public import GIMachine.First.Maximal.Block
public import GIMachine.First.Least.Decode

@[expose] public section

/-!
# The maximal block routine on the bit machine

A primitive action has as many classes as points. The count decoder
handles this boundary as well as the strictly smaller case. The result
occupies register zero and all other registers and memory are restored.
-/

noncomputable section

namespace GI.RAM.First.Maximal

open Window Least

theorem decode_run {n m : ℕ} (f : Fin n → ℕ) (hm : m ≤ n) (hf : ∀ i, f i < n)
    (s : State) (hl : low s) :
    RunsTo decode (s.set 0 (numeral m ++ row (List.ofFn f)))
      (s.set 0 (Codec.nat.put m ++ (Codec.nat.vector n).put f)) (220*(n+1)^3) := by
  let u := s.set 7 (ones m)
  have hd : clearRow (u.set 0 (row (List.ofFn f))) :=
    ⟨⟨hl 2 (by decide),hl 3 (by decide),hl 4 (by decide)⟩,hl 5 (by decide)⟩
  have hr := readVector_run f hf _ (State.set_here ..) hd (hl 6 (by decide))
  rw [State.set_set,State.set_eq _ (show u.reg 0 = [] from hl 0 (by decide))] at hr
  have ht := (stash_run s hl m _).seq (hr.seq (finish_run s hl m _))
  refine ht.mono ?_
  rw [List.length_append,Codec.nat_length]
  have hs := Codec.vector_length_le Codec.nat f n (fun i =>
    (Codec.nat_length (f i)).le.trans (hf i))
  have hh := Nat.pow_le_pow_left (show m+1 ≤ n+1 by omega) 2
  ring_nf at hh hs ⊢
  omega

def program (k : ℕ) := Program.seq Compress.Plain.prepare (.seq (block k) decode)

def A (k : ℕ) := factor k + 2000

theorem price (n m c : ℕ) :
    1 + Compress.Plain.prep n m + (1 + c * size n m ^ E + 220*(n+1)^3) ≤
      (c+2000) * size n m ^ E := by
  have h : 2 + Compress.Plain.prep n m + 220*(n+1)^3 ≤ 2000 * size n m ^ 5 := by
    unfold Compress.Plain.prep size
    ring_nf
    omega
  have ht := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold size; omega)
    (by decide : 5 ≤ E)))
  rw [Nat.add_mul]
  omega

theorem run (k : ℕ) {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
    (gs : List G) (r : Setoid (Fin n)) [DecidableRel r.r]
    (he : ∀ x y, (x,y) ∈ GI.Blocks.search ρ (List.finRange n) gs ↔ r x y)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program k)
      (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put (gs.map ρ.toPerm)))
      (s.set 0 (Codec.nat.put (Tables.BlockIndex.count r) ++
        (Codec.nat.vector n).put (parent r)))
      (A k * size n gs.length ^ E) := by
  have hi := Compress.Plain.prepare_run (gs.map ρ.toPerm) s hl
  rw [List.length_map] at hi
  have ho := decode_run (parent r) (count_le r) (parent_lt r) s hl
  exact (hi.seq ((block_run ρ gs r he k s hl hh).seq ho)).mono (price n gs.length (factor k))

end GI.RAM.First.Maximal
