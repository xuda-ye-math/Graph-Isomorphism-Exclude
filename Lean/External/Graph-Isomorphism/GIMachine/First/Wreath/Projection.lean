module

public import GIMachine.First.Wreath.Embedding
public import GIMachine.First.Meet.Formatter

@[expose] public section

/-!
# Reading the first base coordinate of a wreath element

A numbered row may permute the blocks. To read coordinate zero, find
the unique block sent to zero and inspect its images. This works even
for rows with different local permutations in different blocks.
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

variable {G : Type} [Group G] {d s q : ℕ}

def coordinate (s q : ℕ) (value : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ Finset.range q, if value i = 1 then value (q + (s*i+j)) - q else 0

theorem coordinate_eq (R : Numbered d s G) (z : Wreath G (Fin q))
    (hq : 1 ≤ q) (value : ℕ → ℕ)
    (h : ∀ i : Fin (q+q*s), value i.val = (number R q z i).val+1) (j : Fin s) :
    coordinate s q value j.val = (R.action (z.base ⟨0,hq⟩) j).val+1 := by
  let i := z.outer.symm ⟨0,hq⟩
  have hi : z.outer i = ⟨0,hq⟩ := z.outer.apply_symm_apply _
  have outer (k : Fin q) : value k.val = (z.outer k).val+1 := by
    have e := h (top s k)
    rwa [number_top,top_val,top_val] at e
  rw [coordinate,Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · have v : value i.val = 1 := by rw [outer,hi]
    have e := h (point i j)
    rw [number_point,point_val,point_val,hi] at e
    rw [ite_eq_left v,e]
    simp
    omega
  · intro k hk ne
    let b := (⟨k,Finset.mem_range.mp hk⟩ : Fin q)
    have nz : value b.val ≠ 1 := by
      rw [outer]
      intro eq
      have same : z.outer b = z.outer i := by rw [hi]; exact Fin.ext (Nat.succ.inj eq)
      exact ne (congrArg Fin.val (z.outer.injective same))
    exact ite_eq_right nz

def pull (s q : ℕ) (w : Bits) : Bits :=
  Codec.nat.put (field w 0) ++ (List.range (field w 0+1)).flatMap
    (fun i => Meet.writeRow s (coordinate s q (Meet.image (q+q*s+1) w i)))

def recover (s q : ℕ) (reply : Bits) : Bits :=
  if reply.headD false then true :: pull s q reply.tail else [false]

def read (hq : 1 ≤ q) (z : GeneratorCoset (Source d q G)) :=
  Shared.project ⟨0,hq⟩ (z.project (forget d q G))

def visible (R : Numbered d s G) (hq : 1 ≤ q) (z : GeneratorCoset (Source d q G)) :=
  (read hq z).project R.action

theorem rows_visible (R : Numbered d s G) (hq : 1 ≤ q) (z : GeneratorCoset (Source d q G)) :
    Meet.rows (visible R hq z) =
      (z.generators ++ [z.rep]).map (fun x => R.action ((forget d q G x).base ⟨0,hq⟩)) := by
  simp only [Meet.rows,visible,read,Shared.project,GeneratorCoset.project,List.map_map,
    List.map_append,List.map_cons,List.map_nil]
  rfl

theorem rows_action (R : Numbered d s G) (z : GeneratorCoset (Source d q G)) :
    Meet.rows (z.project (action R q)) = (z.generators ++ [z.rep]).map (action R q) := by
  simp [Meet.rows,GeneratorCoset.project]

theorem pull_eq (R : Numbered d s G) (hq : 1 ≤ q) (z : GeneratorCoset (Source d q G))
    (tail : Bits) :
    pull s q ((Payload.cosetCodec (q+q*s)).put (z.project (action R q)) ++ tail) =
      (Payload.cosetCodec s).put (visible R hq z) := by
  have e := Meet.rows_put (visible R hq z) []
  rw [List.append_nil,List.append_nil,rows_visible] at e
  have count : (z.project (action R q)).generators.length = (visible R hq z).generators.length := by
    simp [visible,read,Shared.project,GeneratorCoset.project]
  rw [pull,Meet.rows_count,count,← Meet.rows_length,e,rows_visible,List.length_map,List.flatMap_map]
  apply congrArg (List.append _)
  apply Meet.produce_list
  intro i
  apply Meet.writeRow_eq
  intro j
  apply coordinate_eq R (forget d q G ((z.generators ++ [z.rep]).get i)) hq
  intro y
  have hi : i.val < (Meet.rows (z.project (action R q))).length := by
    rw [rows_action,List.length_map]
    exact i.isLt
  have h := Meet.rows_image (z.project (action R q)) tail ⟨i.val,hi⟩ y
  simpa only [rows_action,List.get_eq_getElem,List.getElem_map] using! h

theorem recover_eq (R : Numbered d s G) (hq : 1 ≤ q) (z : Option (GeneratorCoset (Source d q G))) :
    recover s q (Meet.tag (z.map (GeneratorCoset.project (action R q)))) =
      Meet.tag (z.map (visible R hq)) := by
  cases z with
  | none => rfl
  | some z =>
    have e := pull_eq R hq z []
    rw [List.append_nil] at e
    exact congrArg (List.cons true) e

theorem compact_eq (R : Numbered d s G) (hq : 1 ≤ q) (z : Option (GeneratorCoset (Source d q G))) :
    Window.compact (z.map (visible R hq)) =
      (shrink R (z.map (read hq))).map (GeneratorCoset.project R.action) := by
  cases z with
  | none => rfl
  | some z =>
    simp only [Window.compact,visible,shrink,Option.map_some,GeneratorCoset.project,Fibers.compress_map]

end GI.RAM.First.Blocks
