module

public import Isomorphism.First.Alternative.Kernel.Extension

@[expose] public section

/-!
# A second local word for the ordinary list compressor

Every selected table fixes its prefix. The remaining images are
one-based values shifted by the same prefix size. All tables are
retained in order until the final compression.
-/

namespace GI.RAM.FrameTable.Kernel

open GI.Faithful Formula First GraphIso

def value (m n : ℕ) (rows : Bits) (i j : ℕ) :=
  Meet.image (m+n+1) rows i (m+j) - m

def output (rows key : Bits) :=
  let m := field key 0
  let n := field key 1
  let l := field rows 0
  Codec.nat.put n ++ (Codec.nat.put l ++
    (List.range l).flatMap (fun i => Meet.writeRow n (value m n rows i)))

variable {d : ℕ} {x : Faithful.Input d} {p : Bound.Monomial} (t : Terminal x p)

theorem fixed_element (i : Fin (fixed t).length) :
    ∃ g : Window.Table x.degree, pad t.m x.degree g = (fixed t).get i := by
  have hm : (fixed t).get i ∈ listGroup (fixed t) :=
    Subgroup.subset_closure (List.get_mem ..)
  rw [fixed_group] at hm
  obtain ⟨g,_,hg⟩ := hm
  exact ⟨g,hg⟩

theorem value_eq (i : Fin (fixed t).length) (j : Fin x.degree) :
    value t.m x.degree (Promotion.list (fixed t)) i.val j.val =
      (suffix t.m x.degree ((fixed t).get i) j).val+1 := by
  have he := list_at (fixed t) [] i (Fin.natAdd t.m j)
  rw [List.append_nil,Fin.val_natAdd] at he
  obtain ⟨g,hg⟩ := fixed_element t i
  rw [value,he,← hg,suffix_pad]
  change (extendFun (1 : Window.Table t.m) g (Fin.natAdd t.m j)).val+1-t.m = _
  rw [extendFun_natAdd,Fin.val_natAdd]
  omega

theorem output_eq :
    output (Promotion.list (fixed t)) (Promotion.key t.cell) =
      Codec.nat.put x.degree ++ Promotion.list (stripped t) := by
  have hc := list_count (fixed t) []
  rw [List.append_nil] at hc
  unfold output
  dsimp only
  rw [(key_rows t.cell).1,(key_rows t.cell).2,hc]
  apply congrArg (List.append _)
  change _ = Codec.nat.put ((fixed t).map (suffix t.m x.degree)).length ++
    ((fixed t).map (suffix t.m x.degree)).flatMap (Codec.permutation x.degree).put
  rw [List.length_map,List.flatMap_map]
  apply congrArg (List.append _)
  apply Meet.produce_list
  intro i
  exact Meet.writeRow_eq _ _ (value_eq t i)

end GI.RAM.FrameTable.Kernel
