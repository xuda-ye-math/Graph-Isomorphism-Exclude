module

public import GIMachine.Quartic.Affine.Advance.Grade

@[expose] public section

/-!
# Bit lengths of chain frames

The same power covers a single step and the suffix accumulated in
the reverse traversal. Neither depends on the number of previous frames.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common
open GI.Tables

namespace Grade

theorem colors (A : Bundle) : A.colors ≤ A.count := by
  have h : Function.Surjective A.color := by
    intro x
    obtain ⟨i,rfl⟩ := A.label.surjective x
    let j : Fin (A.width i) := ⟨0,(by decide : 0 < 5).trans_le (A.large i)⟩
    exact ⟨A.point ⟨i,j⟩,BundleCode.color_point A i j⟩
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ h

variable {i : ℕ} (z : Descent.Leaf i) (a : ℕ)

theorem generators (K : z.M.NormalNode) : (gens z.u K).length ≤ base z a ^ 4 :=
  Size.list (Codec.permutation z.m) (K.gens.map z.u) (two z a)
    (Size.one (by rw [List.length_map]; exact short z a K))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation (source z a) g)

theorem packet (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ base z a) :
    (coverCode z.u C.cover).length ≤ base z a ^ 10 := by
  have ht := two z a
  have hu : C.cover.colors+1 ≤ base z a := (Nat.succ_le_succ (colors C.data.letters)).trans hc
  have hl : C.cover.count ≤ base z a := (Nat.le_succ _).trans hc
  have hw : (colorCode C.cover).length ≤ base z a ^ 3 := by
    unfold colorCode
    apply Size.list Codec.nat _ ht (Size.one (by rw [List.length_map,List.length_finRange]; exact hl))
      (le_refl 1)
    intro t h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    rw [Codec.nat_length]
    exact Size.one ((Nat.succ_le_succ (C.cover.letters.color k).isLt.le).trans hu)
  have hg := generators z a C.chosen
  have hp : ((Codec.permutation C.cover.count).list.put
      (C.cover.input.generators.map C.cover.letters.perm)).length ≤ base z a ^ 4 := by
    rw [cover_letters]
    exact Size.list (Codec.permutation C.data.letters.count) (C.chosen.gens.map (reading C.data)) ht
      (Size.one (by rw [List.length_map]; exact short z a C.chosen))
      (by decide : 1 ≤ 2) (fun g _ => Size.permutation hc g)
  simp only [coverCode,List.length_append,Codec.nat_length]
  exact Size.plus ht (Size.one hc) (Size.plus ht (Size.one hu)
    (Size.plus ht (frame_bound ht hw) (Size.plus ht (frame_bound ht hg) hp)))

theorem quotientBytes (K : z.M.NormalNode) (C : z.M.Packet K)
    (hc : C.data.letters.count+1 ≤ base z a) {n : ℕ} (f : z.M.G →* Perm n)
    (hn : n+1 ≤ base z a) :
    (quotientCode z.u n f C.cover).length ≤ base z a ^ 12 := by
  have ht := two z a
  have h := Size.list (Codec.permutation n) (z.M.gens.map f) ht
    (Size.one (by rw [List.length_map]; exact ambient z a))
    (by decide : 1 ≤ 2) (fun g _ => Size.permutation hn g)
  rw [quotientCode,List.length_append,Codec.nat_length,List.length_append]
  exact Size.plus ht (Size.one hn) (Size.plus ht (frame_bound ht h) (packet z a K C hc))

end Grade

theorem advance_bound (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (A : z.M.Advance K a (z.d+2+Nat.clog 2 z.N)),
      (advanceCode z.u A).length ≤ z.cap ^ c := by
  refine ⟨Grade.exponent i a * 13,?_⟩
  intro z K A
  rw [pow_mul,advanceCode,List.length_append]
  exact Size.plus (Grade.two z a)
    (frame_bound (Grade.two z a) (Grade.generators z a A.next))
    (Grade.quotientBytes z a K A.packet (Grade.retained z a A.layer A.retain A.letters)
      A.quotient.map (Grade.quotient z a A.layer A.charge A.width))

theorem packed_bound (i a : ℕ) :
    ∃ c : ℕ, ∀ (z : Descent.Leaf i) (K : z.M.NormalNode)
      (B : z.M.Packing K a (z.d+2+Nat.clog 2 z.N)),
      (packedCode z.u B).length ≤ z.cap ^ c := by
  refine ⟨Grade.exponent i a * 12,?_⟩
  intro z K B
  rw [pow_mul]
  exact Grade.quotientBytes z a K B.packet (Grade.retained z a K B.retain B.letters)
    B.map (Grade.quotient z a K B.charge B.width)

end GI.RAM.First.Quartic.Inflation.Affine.Principal
