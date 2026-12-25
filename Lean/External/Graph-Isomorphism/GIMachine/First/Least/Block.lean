module

public import GIMachine.First.Least.Solver
public import GIMachine.First.Compress.Plain

@[expose] public section

/-!
# Compiling the choice of one layer

The same degree and list encoder used by the standalone compressor
feeds the block program. The two output components are still in the
compiler's binary format in this module.
-/

noncomputable section

namespace GI.RAM.First.Least

open Window GraphIso GraphIso.Cost GraphIso.TM GI.Faithful.Window.Closed

variable {G : Type} [Group G] {n : ℕ} (ρ : RightAction G (Fin n))
  (gs : List G) (hg : listGroup gs = ⊤) (hn : 2 ≤ n)

def degree := Tables.BlockIndex.count (Tables.Least.relation ρ gs hn)

def parent (i : Fin n) := ((Tables.Least.layer ρ gs hg hn).parent i).val

theorem input_eq : input ρ gs = Compress.Plain.request (gs.map ρ.toPerm) := by
  simp [input,Compress.Plain.request,Compact.rows,List.map_map,Function.comp_def,datum]

theorem input_size : (ser Input (input ρ gs)).length ≤ Compact.width n gs.length := by
  have h := Compress.Plain.in_size (gs.map ρ.toPerm)
  rw [List.length_map,← input_eq] at h
  exact h

theorem parent_lt (i : Fin n) : parent ρ gs hg hn i < n :=
  lt_trans ((Tables.Least.layer ρ gs hg hn).parent i).isLt (Tables.Least.decrease ρ gs hn)

theorem output_size : (ser Output (output ρ gs hg hn)).length ≤ n + (n*(n+1)+1) := by
  change (ser .nat (degree ρ gs hn) ++ ser (.array .nat) (Array.ofFn (parent ρ gs hg hn))).length ≤ _
  rw [List.length_append]
  refine Nat.add_le_add ((nat_size _).trans (Tables.Least.decrease ρ gs hn))
    (row_size _ (Array.size_ofFn ..) ?_)
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  exact lt_of_eq_of_lt (get_ofFn (parent ρ gs hg hn) j) (parent_lt ρ gs hg hn j)

theorem extra (n m : ℕ) : Compact.width n m + (n+(n*(n+1)+1)) + 1 ≤ size n m ^ 10 := by
  apply le_trans _ (Nat.pow_le_pow_right (by unfold size; omega) (by decide : 3 ≤ 10))
  unfold size Compact.width permSize
  ring_nf
  omega

theorem trace :
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (input ρ gs))
        (output ρ gs hg hn) tr ∧
      tr.localCost + (ser Input (input ρ gs)).length +
        (ser Output (output ρ gs hg hn)).length + 1 ≤ 2 * size n gs.length ^ 10 := by
  obtain ⟨tr,hr,hk,_⟩ := entry_run ρ gs hg hn
  rw [Trace.cost_empty] at hk
  have hl := hk.trans (bill_bound _ _)
  have h₁ := input_size ρ gs
  have h₂ := output_size ρ gs hg hn
  have h₃ := extra n gs.length
  exact ⟨tr,hr,by omega⟩

def block (k : ℕ) := Stacks.Compiler.block base entry (Compress.ports k)

def factor (k : ℕ) := Stacks.Compiler.overhead base entry (Compress.ports k) * 2^120

def E : ℕ := 10*120

theorem input_wire :
    Stacks.Compiler.wire Input (input ρ gs) = numeral n ++ tagged 10 both (gs.map ρ.toPerm) := by
  rw [input_eq,Compress.Plain.request,wire_pair,wire_nat,Compact.rows,wire_gens]

theorem output_wire :
    Stacks.Compiler.wire Output (output ρ gs hg hn) =
      numeral (degree ρ gs hn) ++ row (List.ofFn (parent ρ gs hg hn)) := by
  rw [output,wire_pair,wire_nat,wire_array,Array.toList_ofFn]
  rfl

theorem block_run (k : ℕ) (s : State) (hl : low s) (hh : high k s) :
    RunsTo (block k) (s.set 1 (numeral n ++ tagged 10 both (gs.map ρ.toPerm)))
      (s.set 0 (numeral (degree ρ gs hn) ++ row (List.ofFn (parent ρ gs hg hn))))
      (factor k * size n gs.length ^ E) := by
  obtain ⟨tr,hr,hk⟩ := trace ρ gs hg hn
  have h := Stacks.Compiler.internal_run base entry entry_wf (x := input ρ gs)
    (v := output ρ gs hg hn) (tr := tr) hr (Compress.ports k) (s := s)
    ⟨hl 1 (by decide),hl 0 (by decide),hh⟩
  rw [input_wire,output_wire] at h
  have bound := Nat.mul_le_mul_left (Stacks.Compiler.overhead base entry (Compress.ports k))
    (Nat.pow_le_pow_left hk 120)
  rw [Nat.mul_pow,← pow_mul,← Nat.mul_assoc,← E,← factor] at bound
  exact h.mono bound

end GI.RAM.First.Least
