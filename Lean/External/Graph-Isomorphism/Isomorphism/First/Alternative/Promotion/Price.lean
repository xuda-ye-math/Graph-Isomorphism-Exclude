module

public import Isomorphism.First.Alternative.Promotion.Prepare
public import Isomorphism.First.Alternative.Promotion.Visible

@[expose] public section

/-!
# Pricing the raw and shortened lists

Before compression there are at most n cubed single-block entries
and n squared additional ambient generators. After compression each
list has at most n squared entries. The bounds include all headers.
-/

namespace GI.RAM.FrameTable.Promotion

open GI.Faithful

variable {n m : ℕ}

def width (n : ℕ) := (n+2)^5
def allowance (n : ℕ) := (n+2)^20

theorem width_four : (width n)^4 = allowance n := by rw [width,← pow_mul]; rfl

theorem width_pos : 0 < width n := by unfold width; positivity
theorem width_le : width n ≤ allowance n :=
  Nat.pow_le_pow_right (by omega) (show 5 ≤ 20 by decide)

theorem width_ge : n+1 ≤ width n :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)

theorem raw_size (ps : List (Window.Table n)) (hp : ps.length ≤ n^3+n^2) :
    (list ps).length ≤ width n := by
  apply (FrameTable.list_size ps).trans
  apply (Nat.add_le_add (Nat.add_le_add_right hp 1) (Nat.mul_le_mul_right _ hp)).trans
  unfold width
  ring_nf
  omega

theorem short_size (ps : List (Window.Table n)) (hp : ps.length ≤ n^2) :
    (list ps).length ≤ width n :=
  raw_size ps (hp.trans (Nat.le_add_left _ _))

theorem input_length (o : Fin n → Fin m) (ps : List (Window.Table n))
    (hm : m ≤ n) (hp : ps.length ≤ n^2) : (input o ps []).length ≤ width n := by
  have hs := (FrameTable.list_size ps).trans (Nat.add_le_add (Nat.add_le_add_right hp 1)
    (Nat.mul_le_mul_right _ hp))
  have ho := (owners_length o).trans (Nat.add_le_add_left (Nat.mul_le_mul_left n hm) _)
  rw [input_size,packet,List.length_append,show ((Codec.permutation n).list.put []).length = 1
    from rfl,width]
  ring_nf at ho hs ⊢
  omega

theorem list_time {l : ℕ} (hl : l ≤ n^3) : (n+1)^2*l ≤ width n := by
  apply (Nat.mul_le_mul_left _ hl).trans
  unfold width
  ring_nf
  omega

theorem count_time {l : ℕ} (hl : l ≤ n^2) : (n+1)^2*l ≤ width n := by
  apply (Nat.mul_le_mul_left _ hl).trans
  unfold width
  ring_nf
  omega

theorem compress_width {l : ℕ} (hl : l ≤ n^3+n^2) : 16+n+l ≤ (n+2)^4 := by
  ring_nf
  omega

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

theorem kernel_count : (kernel t).length ≤ x.degree^2 := by
  rw [kernel,List.length_map]
  exact t.short

theorem blocks_count : (blocks t).length ≤ x.degree^3 := by
  rw [blocks,List.length_map]
  exact t.all_length

theorem ambient_count (x : Faithful.Input d) : (ambient x).length ≤ x.degree^2 := by
  rw [ambient,List.length_map]
  exact x.compact.1

theorem raw_count : (blocks t ++ ambient x).length ≤ x.degree^3+x.degree^2 := by
  rw [List.length_append]
  exact Nat.add_le_add (blocks_count t) (ambient_count x)

theorem root_count : (roots t.frame).length ≤ x.degree^2 := by
  rw [roots,List.length_map]
  exact t.shorten_length t.allGens

theorem cosets_length (x : Faithful.Input d) : (false :: cosets x).length ≤ width x.degree := by
  have hm := x.compressed_size x.compact
  change 16 + (Codec.nat.put x.degree ++ ((Codec.permutation x.degree).list.put (ambient x) ++
    ((Codec.permutation x.degree).list.put (relations x.toInternal) ++ cosets x))).length ≤ _ at hm
  simp only [List.length_append] at hm
  rw [width,List.length_cons]
  omega

theorem payload_length : t.promote.payload.encode.length ≤ width x.degree :=
  (Nat.le_add_left _ 16).trans (t.promote.compressed_size t.promote.compact)

end GI.RAM.FrameTable.Promotion
