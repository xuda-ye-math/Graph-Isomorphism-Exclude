module

public import GIMachine.Window.Rows
public import GIMachine.Encoding.Perm

@[expose] public section

/-!
# Decoding one of the two directions of a permutation table
-/

namespace GI.RAM.Window

abbrev Table (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} (p : Table n)

def values := List.ofFn (fun i => (p i).val)

def table := row (values p)

def both := table p ++ table p⁻¹

def clean (s : State) := clearRow s ∧ s.reg 6 = []

theorem values_length : (values p).length = n := List.length_ofFn

theorem values_lt (k : ℕ) (hk : k ∈ values p) : k < n := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
  exact (p i).isLt

theorem labels_eq : labels (values p) = entries p := by
  simp only [values,labels,entries,List.ofFn_eq_map,List.flatMap_map]
  rfl

theorem table_length : ((Codec.permutation n).put p).length ≤ (n+1)^2 := by
  apply (Codec.permutation_length_le p).trans
  ring_nf
  exact le_rfl

theorem table_run (s : State) (w : Bits) (h : s.reg 0 = table p ++ w) (hd : clean s) :
    RunsTo readRow s ((s.set 0 w).set 6 ((Codec.permutation n).put p)) (120*(n+1)^3) := by
  have he := readRow_run _ _ (values_length p) (values_lt p) _ _ h hd.1
  rw [labels_eq,hd.2,List.append_nil,← permutation_put] at he
  exact he

def skipTable := Program.seq readRow (clear 6)

theorem skipTable_run (s : State) (w : Bits) (h : s.reg 0 = table p ++ w) (hd : clean s) :
    RunsTo skipTable s (s.set 0 w) (124*(n+1)^3) := by
  have he := (table_run p s w h hd).seq (clear_exec _ 6 _ (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 6 = [] from hd.2)] at he
  have hl := table_length p
  refine he.mono ?_
  ring_nf at hl ⊢
  omega

def pushTable := Program.seq readRow (transfer 6 7)

theorem pushTable_run (s : State) (w : Bits) (h : s.reg 0 = table p ++ w) (hd : clean s) :
    RunsTo pushTable s ((s.set 0 w).set 7 (((Codec.permutation n).put p).reverse ++ s.reg 7))
      (127*(n+1)^3) := by
  have he := (table_run p s w h hd).seq
    (transfer_exec _ (show 6 ≠ 7 by decide) _ (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 6 = [] from hd.2),
    State.set_other _ (show 7 ≠ 6 by decide),State.set_other _ (show 7 ≠ 0 by decide)] at he
  have hl := table_length p
  refine he.mono ?_
  ring_nf at hl ⊢
  omega

def forward := Program.seq pushTable skipTable

theorem forward_run (s : State) (w : Bits) (h : s.reg 0 = both p ++ w) (hd : clean s) :
    RunsTo forward s ((s.set 0 w).set 7 (((Codec.permutation n).put p).reverse ++ s.reg 7))
      (252*(n+1)^3) := by
  rw [both,List.append_assoc] at h
  have he := (pushTable_run p s _ h hd).seq
    (skipTable_run p⁻¹ _ w (by simp) hd)
  rw [set_order _ (show 0 < 7 by decide),State.set_set] at he
  exact he.mono (by have : 0 < (n+1)^3 := by positivity
                    omega)

end GI.RAM.Window
