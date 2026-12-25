module

public import GIMachine.First.Request.Fields
public import GIMachine.First.Visible
public import GIMachine.Window.Wire
public import GIMachine.Window.Option

@[expose] public section

/-!
# The exact wire format of a first-table cell

The row numbers precede a shared suffix containing both degrees and
the paired columns. The optional answer inverts the representative
once before serialization to match the existing coset decoder.
-/

namespace GI.RAM.First.Compiler

open Window GraphIso GraphIso.Cost Stacks.Compiler

variable {p x : ℕ} (ps : List (Window.Table p × Window.Table x)) (i j : Fin x)

theorem column_wire (g : Window.Table p × Window.Table x) :
    wire Column (column g) = Request.pairWire g := by
  rw [column,wire_pair,wire_perm,wire_perm]
  rfl

theorem columns_wire : wire Columns (columns ps) = Request.packed ps := by
  induction ps with
  | nil => rfl
  | cons g ps ih =>
    rw [columns,List.map_cons,wire_cons,column_wire,Request.packed,tagged_cons]
    exact congrArg (fun ys => Codec.nat.put 11 ++ (Request.pairWire g ++ ys)) ih

theorem input_wire :
    wire Input (input ps i j) = numeral i.val ++ (numeral j.val ++ Request.args ps) := by
  rw [input,wire_pair,wire_nat,wire_pair,wire_nat,wire_pair,wire_nat,wire_pair,
    wire_nat,columns_wire]
  rfl

theorem answer_some (z : GeneratorCoset (Window.Table p)) :
    wire Output (answer (some z)) = Codec.nat.put 9 ++ Window.fields z.rep⁻¹ z.generators := by
  change Codec.nat.put 9 ++ wire (Ty.coset .unit)
    (PermData.ofPerm z.rep⁻¹,p,z.generators.map PermData.ofPerm,()) = _
  rw [wire_pair,wire_perm,wire_pair,wire_nat,wire_pair,wire_gens,
    show wire .unit () = [] from rfl,List.append_nil]
  rfl

theorem answer_none (p : ℕ) :
    wire Output (answer (p := p) none) = Codec.nat.put 8 := rfl

end GI.RAM.First.Compiler
