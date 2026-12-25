module

public import GIMachine.First.Request.Prepare
public import GIMachine.WindowInput.Pair.Point

@[expose] public section

/-!
# Looking up the colour labels

The key is one greater than its zero-based position because the length
field occupies index zero. The cost uses the actual unary vector length.
-/

namespace GI.RAM.First.Colour

open Request WindowInput

variable {x : ℕ}

theorem split (col : Fin x → ℕ) (i : Fin x) :
    ∃ (front : List ℕ) (rest : Bits), front.length = i.val+1 ∧
      vector col = fields front ++ (Codec.nat.put (col i) ++ rest) := by
  have hi : i.val+1 < (x :: List.ofFn col).length := by simp
  obtain ⟨front,rest,hf,e⟩ := fields_at _ _ hi
  refine ⟨front,rest,hf,?_⟩
  change Codec.nat.put (List.ofFn col).length ++ fields (List.ofFn col) = _
  simpa [fields_cons] using e

theorem value_le (col : Fin x → ℕ) (i : Fin x) : col i ≤ (vector col).length := by
  obtain ⟨_,_,_,e⟩ := split col i
  rw [e,List.length_append,List.length_append,Codec.nat_length]
  omega

theorem lookup_run (col : Fin x → ℕ) (i : Fin x) (k : ℕ) (hk : k ≠ 5)
    (s : State) (h : s.reg 28 = vector col) (hi : s.reg k = ones (i.val+1))
    (h₅ : s.reg 5 = []) (h₆ : s.reg 6 = []) :
    RunsTo (access 28 k 5 6) s (s.set k (ones (col i))) (19*(vector col).length+11) := by
  obtain ⟨front,rest,hf,e⟩ := split col i
  obtain ⟨_,hr,hc⟩ := access_exec s (show 28 ≠ 5 by decide) (show 28 ≠ 6 by decide)
    (by decide) hk front _ rest (h.trans e) (by rw [hf,hi]) h₅ h₆
  exact hr.within.mono (by rw [h] at hc; exact hc)

def lookup := Program.seq (access 28 3 5 6) (access 28 4 5 6)

theorem lookup_pair (col : Fin x → ℕ) (i j : Fin x) (s : State)
    (h : s.reg 28 = vector col) (hi : s.reg 3 = ones (i.val+1))
    (hj : s.reg 4 = ones (j.val+1)) (h₅ : s.reg 5 = []) (h₆ : s.reg 6 = []) :
    RunsTo lookup s ((s.set 3 (ones (col i))).set 4 (ones (col j)))
      (38*(vector col).length+23) := by
  have hr := (lookup_run col i 3 (by decide) s h hi h₅ h₆).seq
    (lookup_run col j 4 (by decide) _ (by simp [h]) (by simp [hj])
      (by simp [h₅]) (by simp [h₆]))
  exact hr.mono (by omega)

end GI.RAM.First.Colour
