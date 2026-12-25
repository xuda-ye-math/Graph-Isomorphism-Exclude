module

public import GIMachine.WindowInput.Assemble
public import GIMachine.Window.Wire
public import GIMachine.Window.Program
public import GIReduce.Bound.Window.Packet

@[expose] public section

/-!
# Matching the compiled procedure's input

The mask is constructed externally by writes to an initially false
array. Its validity on the full list implies that the entire array is
true. This justifies the cheaper direct serialization used here.
-/

namespace GI.RAM.WindowInput

open Window Stacks GI.Faithful.Window GraphIso GraphIso.Cost

theorem full_mask (n : ℕ) : (Bridge.mask n).2.toList = ones n := by
  have hv := Bridge.mask_valid n
  apply List.ext_getElem
  · rw [Array.length_toList,hv.size_mask,ones_length]
  intro i hi hj
  have hin : i < n := by simpa only [ones_length] using hj
  have hi' : i < (Bridge.mask n).2.size := by rwa [hv.size_mask]
  have hb := (hv.mask_iff i hin).mpr (List.mem_range.mpr hin)
  rw [Array.getElem_toList]
  unfold ones at hj ⊢
  rw [List.getElem_replicate]
  simpa [getB,Array.getD,hi'] using hb

theorem mask_wire (n : ℕ) : Compiler.wire Ty.win (Bridge.mask n) = maskBits n := by
  have hb : Compiler.wire Ty.bool = flag := by funext b; cases b <;> rfl
  change Compiler.wire (.prod (.list .nat) (.array .bool))
    (List.range n,(Bridge.mask n).2) = _
  rw [wire_pair]
  change Compiler.wire (.list .nat) (List.range n) ++
    Compiler.wire (.list .bool) (Bridge.mask n).2.toList.reverse = _
  rw [full_mask,ones_reverse,wire_list,wire_list,hb,
    show Compiler.wire .nat = numeral from funext wire_nat]
  rfl

theorem colour_wire (q : Task) :
    Compiler.wire Ty.str (Bridge.colours q) = colourBits (List.ofFn q.mark) := by
  rw [wire_array,Bridge.colours,Array.toList_ofFn,colourBits,marks,List.map_ofFn]
  rfl

theorem local_eq (q : Task) :
    q.encode = localBits q.gens q.shift (List.ofFn q.mark) := by
  change Codec.nat.put q.n ++ ((Codec.permutation q.n).list.put q.gens ++
    (Codec.permutation q.n).put q.shift) ++ List.ofFn q.mark = _
  rw [localBits,List.append_assoc,List.append_assoc]

theorem start_eq (q : Task) :
    start q = compilerBits q.gens q.shift (List.ofFn q.mark) := by
  change Compiler.wire Closed.inputType (Closed.input q) = _
  rw [Closed.input,wire_pair,wire_pair,wire_pair,mask_wire,wire_pair,wire_perm,wire_pair]
  rw [compilerBits,prefixBits,groupBits,List.length_ofFn,colour_wire,
    wire_nat,Bridge.generators,wire_gens]
  simp only [List.append_assoc]

end GI.RAM.WindowInput
