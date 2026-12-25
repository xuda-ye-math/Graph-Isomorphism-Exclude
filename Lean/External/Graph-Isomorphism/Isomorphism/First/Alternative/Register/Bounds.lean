module

public import Isomorphism.First.Alternative.Register.Program

@[expose] public section

/-!
# Uniform costs in the internal presentation size

Even a noncompact presentation has at most quadratically many
kernel roots. The packet is polynomial in its own presentation size.
Both the runtime and the complete output vector are covered.
-/

namespace GI.RAM.FrameTable

open GI.Faithful GI.Faithful.Ordinary

theorem owners_length {n m : ℕ} (o : Fin n → Fin m) :
    (owners o).length ≤ n + 1 + n * m := by
  let f := fun z => (o z).val
  have h := Codec.nat.vector_length_le f m (by
    intro i
    rw [Codec.nat_length]
    exact (o i).isLt)
  simpa only [Codec.vector,Codec.via,Codec.list,List.length_ofFn,owners,fields,List.flatMap_cons,f] using h

theorem list_size {n : ℕ} (gs : List (Window.Table n)) :
    ((Codec.permutation n).list.put gs).length ≤ gs.length+1 + gs.length*(n+1)^2 :=
  (Codec.permutation n).list_length_le gs ((n+1)^2) (fun p _ => Window.table_length p)

variable {d : ℕ} {j : Internal d} (F : Frame j)

def request := input F.owner (roots F) (relations j)

theorem packet_length :
    (packet (roots F) (relations j)).length ≤
      j.measure^2 + 1 + j.measure^4 + (j.measure + 1 + j.measure^3) := by
  have hg : (roots F).length ≤ j.measure^2 := by rw [roots,List.length_map]; exact F.short
  have hr : (relations j).length ≤ j.measure := by
    rw [relations,List.length_map]
    exact j.header.2.2
  have hn := Nat.pow_le_pow_left j.header.1 2
  rw [packet,List.length_append,show j.measure^4 = j.measure^2 * j.measure^2 from pow_add _ 2 2,
    show j.measure^3 = j.measure * j.measure^2 from pow_succ' _ 2]
  exact Nat.add_le_add
    ((list_size _).trans (Nat.add_le_add (Nat.add_le_add_right hg _) (Nat.mul_le_mul hg hn)))
    ((list_size _).trans (Nat.add_le_add (Nat.add_le_add_right hr _) (Nat.mul_le_mul hr hn)))

private theorem numerical {M : ℕ} (h : 16 ≤ M) :
    M + M + 2*(M+M^2) + 2*(M^2 + 1 + M^4 + (M+1+M^3)) + 4 ≤ M^5 := by
  have h₂ := Nat.mul_le_mul_right M h
  have h₃ := Nat.mul_le_mul_right (M^2) h
  have h₄ := Nat.mul_le_mul_right (M^3) h
  have h₅ := Nat.mul_le_mul_right (M^4) h
  ring_nf at h₂ h₃ h₄ h₅
  omega

theorem request_length : (request F).length ≤ j.measure^5 := by
  have hm := F.count.trans j.header.1
  have hn := j.degree_le_measure
  have ht : (owners F.owner).length ≤ j.measure + j.measure^2 := by
    rw [sq]
    exact (owners_length _).trans (Nat.add_le_add j.header.1 (Nat.mul_le_mul hn hm))
  rw [request,input_size]
  apply le_trans _ (numerical j.min_measure)
  have hl := packet_length F
  omega

theorem machine_price : 806*(request F).length^4 ≤ j.measure^23 := by
  have hc : 806 ≤ j.measure^3 :=
    (by decide : 806 ≤ 16^3).trans (Nat.pow_le_pow_left j.min_measure 3)
  have he := Nat.mul_le_mul hc (Nat.pow_le_pow_left (request_length F) 4)
  rw [← pow_mul, ← pow_add] at he
  exact he

theorem run_internal (h : Pointwise F) (s : State) (hs : ready s) (hi : s.reg 0 = request F) :
    RunsTo program s ((s.set 0 []).set 1 (vector (lookupList F))) (j.measure^23) :=
  (run _ _ _ _ (represents F h) s hs hi).mono
    ((Nat.mul_le_mul_right _ (show 800 ≤ 806 by decide)).trans (machine_price F))

theorem run_external (h : Pointwise F) :
    RunsIn program (request F) (vector (lookupList F)) (j.measure^23) :=
  (external _ _ _ _ (represents F h)).mono (machine_price F)

end GI.RAM.FrameTable
