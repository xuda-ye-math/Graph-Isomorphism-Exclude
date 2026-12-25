module

public import GIMachine.First.Least.Block
public import GIMachine.First.Least.Decode

@[expose] public section

/-!
# A deterministic least-layer choice on the bit machine

An arbitrary row action is given by its list of numerical generators.
All registers outside the working banks and all memory are preserved.
-/

noncomputable section

namespace GI.RAM.First.Least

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
    (gs : List G) (hg : listGroup gs = ⊤) (hn : 2 ≤ n) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (program k)
      (s.set 0 (Codec.nat.put n ++ (Codec.permutation n).list.put (gs.map ρ.toPerm)))
      (s.set 0 (Codec.nat.put (degree ρ gs hn) ++ (Codec.nat.vector n).put (parent ρ gs hg hn)))
      (A k * size n gs.length ^ E) := by
  have hi := Compress.Plain.prepare_run (gs.map ρ.toPerm) s hl
  rw [List.length_map] at hi
  have ho := decode_run (m := degree ρ gs hn) (parent ρ gs hg hn)
    (Tables.Least.decrease ρ gs hn) (parent_lt ρ gs hg hn) s hl
  exact (hi.seq ((block_run ρ gs hg hn k s hl hh).seq ho)).mono (price n gs.length (factor k))

end GI.RAM.First.Least
