module

public import GIMachine.Quartic.Affine.Advance.Cost
public import GIMachine.Enumeration.Affine.Advance.Grade
public import GIMachine.Enumeration.Affine.Descent.Problem
public import GIReduce.Bound.Enumeration.Inflation.Scale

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

theorem enumerationGenerators (K : z.M.NormalNode) : (gens z.u K).length ≤ enumerationBase z a ^ 4 :=
  Size.list (Codec.permutation z.m) (K.gens.map z.u) (enumerationTwo z a)
    (Size.one (by rw [List.length_map]; exact enumerationShort z a K))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation (enumerationSource z a) g)

theorem enumerationPacket (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ enumerationBase z a) :
    (coverCode z.u C.cover).length ≤ enumerationBase z a ^ 10 := by
  have ht := enumerationTwo z a
  have hu : C.cover.colors+1 ≤ enumerationBase z a := (Nat.succ_le_succ (colors C.data.letters)).trans hc
  have hl : C.cover.count ≤ enumerationBase z a := (Nat.le_succ _).trans hc
  have hw : (colorCode C.cover).length ≤ enumerationBase z a ^ 3 := by
    unfold colorCode
    apply Size.list Codec.nat _ ht (Size.one (by rw [List.length_map,List.length_finRange]; exact hl))
      (le_refl 1)
    intro t h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    rw [Codec.nat_length]
    exact Size.one ((Nat.succ_le_succ (C.cover.letters.color k).isLt.le).trans hu)
  have hg := enumerationGenerators z a C.chosen
  have hp : ((Codec.permutation C.cover.count).list.put
      (C.cover.input.generators.map C.cover.letters.perm)).length ≤ enumerationBase z a ^ 4 := by
    rw [cover_letters]
    exact Size.list (Codec.permutation C.data.letters.count) (C.chosen.gens.map (reading C.data)) ht
      (Size.one (by rw [List.length_map]; exact enumerationShort z a C.chosen))
      (by decide : 1 ≤ 2) (fun g _ => Size.permutation hc g)
  simp only [coverCode,List.length_append,Codec.nat_length]
  exact Size.plus ht (Size.one hc) (Size.plus ht (Size.one hu)
    (Size.plus ht (frame_bound ht hw) (Size.plus ht (frame_bound ht hg) hp)))

theorem enumerationQuotientBytes (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ enumerationBase z a) {n : ℕ} (f : z.M.G →* Perm n)
    (hn : n+1 ≤ enumerationBase z a) :
    (quotientCode z.u n f C.cover).length ≤ enumerationBase z a ^ 12 := by
  have ht := enumerationTwo z a
  have h := Size.list (Codec.permutation n) (z.M.gens.map f) ht
    (Size.one (by rw [List.length_map]; exact enumerationAmbient z a))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation hn g)
  rw [quotientCode,List.length_append,Codec.nat_length,List.length_append]
  exact Size.plus ht (Size.one hn) (Size.plus ht (frame_bound ht h) (enumerationPacket z a K C hc))

end Grade

theorem advance_bound_enumeration (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.enumerationCap ^ c := by
  refine ⟨Grade.exponent i a * 13,?_⟩
  intro z K A
  rw [pow_mul,advanceCode,List.length_append]
  exact Size.plus (Grade.enumerationTwo z a)
    (frame_bound (Grade.enumerationTwo z a) (Grade.enumerationGenerators z a A.next))
    (Grade.enumerationQuotientBytes z a K A.packet (Grade.enumerationRetained z a A.layer A.retain A.letters)
      A.quotient.map (Grade.enumerationQuotient z a A.layer A.charge A.width))

theorem packed_bound_enumeration (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.enumerationCap ^ c := by
  refine ⟨Grade.exponent i a * 12,?_⟩
  intro z K B
  rw [pow_mul]
  exact Grade.enumerationQuotientBytes z a K B.packet (Grade.enumerationRetained z a K B.retain B.letters)
    B.map (Grade.enumerationQuotient z a K B.charge B.width)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
