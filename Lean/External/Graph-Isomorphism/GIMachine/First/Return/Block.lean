module

public import GIMachine.First.Return.Prepare
public import GIMachine.First.Lift.Interface
public import GIMachine.First.Compiler.Block

@[expose] public section

/-!
# Compiling the first-coordinate lifting procedure

Both degrees and the two list lengths contribute to the size bound.
The projection list is serialized in exactly its input order.
-/

noncomputable section

namespace GI.RAM.First.Return

open GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

variable {p x : ℕ} (ps ys : List (Window.Table p × Window.Table x))

theorem input_wire :
    Stacks.Compiler.wire Lift.Input (Lift.input ps ys) = wire ps ys := by
  rw [Lift.input,Window.wire_pair,Window.wire_nat,Window.wire_pair,Window.wire_nat,
    Window.wire_pair,Compiler.columns_wire,Window.wire_gens,wire,Request.args,
    List.append_assoc,List.append_assoc]

def requestSize (p x m l : ℕ) :=
  p+1 + (x+1 + (m*(permSize p+permSize x+1)+1 + (l*(permSize p+1)+1)))

theorem request_size :
    (ser Lift.Input (Lift.input ps ys)).length ≤ requestSize p x ps.length ys.length := by
  have hl := list_size Ty.perm ((ys.map Prod.fst).map PermData.ofPerm) (permSize p) (by
    intro g hg
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hg
    exact perm_size (PermData.valid_ofPerm a))
  rw [List.length_map,List.length_map] at hl
  change (ser .nat p ++ (ser .nat x ++ (ser Columns (columns ps) ++
    ser Ty.gens ((ys.map Prod.fst).map PermData.ofPerm)))).length ≤ _
  simp only [List.length_append]
  exact Nat.add_le_add (nat_size p) (Nat.add_le_add (nat_size x)
    (Nat.add_le_add (Compiler.columns_size ps) hl))

theorem sizes (p x m l : ℕ) :
    requestSize p x m l + (l*(permSize p+permSize x+1)+1) + 1 ≤ Lift.volume p x m l ^ 4 := by
  unfold requestSize permSize Lift.volume
  ring_nf
  omega

theorem io :
    (ser Lift.Input (Lift.input ps ys)).length + (ser Columns (columns ys)).length + 1 ≤
      Lift.volume p x ps.length ys.length ^ 4 :=
  (Nat.add_le_add_right (Nat.add_le_add (request_size ps ys)
    (Compiler.columns_size ys)) _).trans (sizes _ _ _ _)

def ports (k : ℕ) : Stacks.Ports := ⟨1,0,30+k,by decide,by omega,by omega⟩

def block (L : Lift.Solver) (k : ℕ) := Stacks.Compiler.block base L.entry (ports k)

def overhead (L : Lift.Solver) (k : ℕ) := Stacks.Compiler.overhead base L.entry (ports k)

def exponent (L : Lift.Solver) := max L.k 4 * 120

def factor (L : Lift.Solver) (k : ℕ) := overhead L k * 2^120

theorem block_run (L : Lift.Solver) (k : ℕ)
    (hi : Set.InjOn Prod.fst (listGroup ps : Set (Window.Table p × Window.Table x))) (hy : ∀ y ∈ ys, y ∈ listGroup ps)
    (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block L k) (s.set 1 (wire ps ys)) (s.set 0 (Request.packed ys))
      (factor L k * Lift.volume p x ps.length ys.length ^ exponent L) := by
  obtain ⟨tr,hr,ht⟩ := L.run ps ys hi hy
  have he := Stacks.Compiler.internal_run base L.entry L.entry_wf (x := Lift.input ps ys)
    (v := columns ys) (tr := tr) hr (ports k) (s := s) ⟨hl 1 (by decide),hl 0 (by decide),hh⟩
  rw [input_wire,Compiler.columns_wire] at he
  refine he.mono ?_
  rw [Nat.add_assoc tr.localCost,Nat.add_assoc tr.localCost]
  exact Compiler.scale _ _ _ _ (by unfold Lift.volume; omega) ht (io ps ys)

end GI.RAM.First.Return
