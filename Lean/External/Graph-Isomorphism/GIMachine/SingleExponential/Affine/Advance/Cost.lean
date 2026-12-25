module

public import GIMachine.Quartic.Affine.Advance.Cost
public import GIMachine.SingleExponential.Affine.Advance.Grade
public import GIMachine.SingleExponential.Affine.Descent.Problem
public import GIReduce.Bound.SingleExponential.Inflation.Scale

@[expose] public section

/-!
# Bit lengths of chain frames
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Tables

namespace Grade

variable {i : ℕ} (z : Descent.Leaf i) (a : ℕ)

theorem singleExponentialGenerators (K : z.M.NormalNode) : (gens z.u K).length ≤ singleExponentialBase z a ^ 4 :=
  Size.list (Codec.permutation z.m) (K.gens.map z.u) (singleExponentialTwo z a)
    (Size.one (by rw [List.length_map]; exact singleExponentialShort z a K))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation (singleExponentialSource z a) g)

theorem singleExponentialPacket (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ singleExponentialBase z a) :
    (coverCode z.u C.cover).length ≤ singleExponentialBase z a ^ 10 := by
  have ht := singleExponentialTwo z a
  have hu : C.cover.colors+1 ≤ singleExponentialBase z a := (Nat.succ_le_succ (colors C.data.letters)).trans hc
  have hl : C.cover.count ≤ singleExponentialBase z a := (Nat.le_succ _).trans hc
  have hw : (colorCode C.cover).length ≤ singleExponentialBase z a ^ 3 := by
    unfold colorCode
    apply Size.list Codec.nat _ ht (Size.one (by rw [List.length_map,List.length_finRange]; exact hl))
      (le_refl 1)
    intro t h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    rw [Codec.nat_length]
    exact Size.one ((Nat.succ_le_succ (C.cover.letters.color k).isLt.le).trans hu)
  have hg := singleExponentialGenerators z a C.chosen
  have hp : ((Codec.permutation C.cover.count).list.put
      (C.cover.input.generators.map C.cover.letters.perm)).length ≤ singleExponentialBase z a ^ 4 := by
    rw [cover_letters]
    exact Size.list (Codec.permutation C.data.letters.count) (C.chosen.gens.map (reading C.data)) ht
      (Size.one (by rw [List.length_map]; exact singleExponentialShort z a C.chosen))
      (by decide : 1 ≤ 2) (fun g _ => Size.permutation hc g)
  simp only [coverCode,List.length_append,Codec.nat_length]
  exact Size.plus ht (Size.one hc) (Size.plus ht (Size.one hu)
    (Size.plus ht (frame_bound ht hw) (Size.plus ht (frame_bound ht hg) hp)))

theorem singleExponentialQuotientBytes (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ singleExponentialBase z a) {n : ℕ} (f : z.M.G →* Perm n)
    (hn : n+1 ≤ singleExponentialBase z a) :
    (quotientCode z.u n f C.cover).length ≤ singleExponentialBase z a ^ 12 := by
  have ht := singleExponentialTwo z a
  have h := Size.list (Codec.permutation n) (z.M.gens.map f) ht
    (Size.one (by rw [List.length_map]; exact singleExponentialAmbient z a))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation hn g)
  rw [quotientCode,List.length_append,Codec.nat_length,List.length_append]
  exact Size.plus ht (Size.one hn) (Size.plus ht (frame_bound ht h) (singleExponentialPacket z a K C hc))

end Grade

theorem advance_bound_singleExponential (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.singleExponentialCap ^ c := by
  refine ⟨Grade.exponent i a * 13,?_⟩
  intro z K A
  rw [pow_mul,advanceCode,List.length_append]
  exact Size.plus (Grade.singleExponentialTwo z a)
    (frame_bound (Grade.singleExponentialTwo z a) (Grade.singleExponentialGenerators z a A.next))
    (Grade.singleExponentialQuotientBytes z a K A.packet (Grade.singleExponentialRetained z a A.layer A.retain A.letters)
      A.quotient.map (Grade.singleExponentialQuotient z a A.layer A.charge A.width))

theorem packed_bound_singleExponential (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.singleExponentialCap ^ c := by
  refine ⟨Grade.exponent i a * 12,?_⟩
  intro z K B
  rw [pow_mul]
  exact Grade.singleExponentialQuotientBytes z a K B.packet (Grade.singleExponentialRetained z a K B.retain B.letters)
    B.map (Grade.singleExponentialQuotient z a K B.charge B.width)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
