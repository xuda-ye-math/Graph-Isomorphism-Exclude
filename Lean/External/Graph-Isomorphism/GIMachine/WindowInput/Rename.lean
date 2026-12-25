module

public import GIMachine.Bounded
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

/-!
# Relocating bit programs without paying a copy cost

A fixed permutation of register names acts on the entire finite program.
Runtime addresses still consist of the same bit strings. The proof handles
arbitrary continuations, including code outside the relocated block.
-/

namespace GI.RAM

variable (ρ : Equiv.Perm ℕ)

def State.rename (s : State) : State := ⟨s.reg ∘ ρ.symm, s.mem⟩

def Test.rename : Test → Test
  | .empty i => .empty (ρ i)
  | .nonempty i => .nonempty (ρ i)
  | .top i => .top (ρ i)

def Op.rename : Op → Op
  | .push i b => .push (ρ i) b
  | .pop i => .pop (ρ i)
  | .load i j => .load (ρ i) (ρ j)
  | .store i j => .store (ρ i) (ρ j)

def Program.rename : Program → Program
  | .skip => .skip
  | .op a => .op (a.rename ρ)
  | .seq p q => .seq (rename p) (rename q)
  | .branch b p q => .branch (b.rename ρ) (rename p) (rename q)
  | .loop b p => .loop (b.rename ρ) (rename p)

def Config.rename (z : Config) : Config :=
  ⟨z.todo.map (Program.rename ρ), z.state.rename ρ⟩

theorem State.rename_symm (s : State) : (s.rename ρ).rename ρ.symm = s := by
  simp [rename, Function.comp_def]

theorem State.rename_set (s : State) (i : ℕ) (v : Bits) :
    (s.set i v).rename ρ = (s.rename ρ).set (ρ i) v := by
  simp [rename, set, Function.comp_def, Equiv.symm_apply_eq]

theorem State.rename_reg (s : State) (i : ℕ) : (s.rename ρ).reg (ρ i) = s.reg i := by
  simp [rename]

theorem Test.rename_symm (b : Test) : (b.rename ρ).rename ρ.symm = b := by
  cases b <;> simp [rename]

theorem Test.rename_eval (s : State) (b : Test) :
    (b.rename ρ).eval (s.rename ρ) = b.eval s := by
  cases b <;> simp [rename,eval,State.rename_reg]

theorem Op.rename_symm (a : Op) : (a.rename ρ).rename ρ.symm = a := by
  cases a <;> simp [rename]

theorem Op.rename_apply (s : State) (a : Op) :
    (a.rename ρ).apply (s.rename ρ) = (a.apply s).rename ρ := by
  cases a <;> simp only [rename,apply,State.rename_reg,State.rename_set]
  all_goals rfl

theorem Op.rename_cost (s : State) (a : Op) :
    (a.rename ρ).cost (s.rename ρ) = a.cost s := by
  cases a <;> simp [rename,cost,State.rename_reg]

theorem Program.rename_symm (p : Program) : (p.rename ρ).rename ρ.symm = p := by
  induction p <;> simp [rename,Op.rename_symm,Test.rename_symm, *]

theorem rename_list (k : List Program) :
    (k.map (Program.rename ρ)).map (Program.rename ρ.symm) = k := by
  simp [List.map_map,Function.comp_def,Program.rename_symm]

theorem rename_step (p : Program) (k : List Program) (s : State) :
    step (p.rename ρ) (k.map (Program.rename ρ)) (s.rename ρ) =
      ((step p k s).1,(step p k s).2.rename ρ) := by
  cases p <;> simp [Program.rename,step,Config.rename,Test.rename_eval,
    Op.rename_cost,Op.rename_apply]
  all_goals split <;> rfl

theorem Halts.rename {z : Config} {n : ℕ} {s : State} (h : Halts z n s) :
    Halts (z.rename ρ) n (s.rename ρ) := by
  induction h with
  | done s => exact .done _
  | @next p k s t c n cfg move tail ih =>
    exact .next ((rename_step ρ p k s).trans (by rw [move])) ih

theorem Executes.rename {p : Program} {s t : State} {n : ℕ} (h : Executes p s t n) :
    Executes (p.rename ρ) (s.rename ρ) (t.rename ρ) n := by
  intro k v m tail
  have x := tail.rename ρ.symm
  simp only [Config.rename, State.rename_symm] at x
  have e := (h x).rename ρ
  simp only [Config.rename,List.map_cons] at e
  have hk := rename_list ρ.symm k
  have hv := State.rename_symm ρ.symm v
  simp only [Equiv.symm_symm] at hk hv
  rw [hk,hv] at e
  exact e

theorem RunsTo.rename {p : Program} {s t : State} {n : ℕ} (h : RunsTo p s t n) :
    RunsTo (p.rename ρ) (s.rename ρ) (t.rename ρ) n := by
  obtain ⟨k,hk,le⟩ := h
  exact ⟨k,hk.rename ρ,le⟩

end GI.RAM
