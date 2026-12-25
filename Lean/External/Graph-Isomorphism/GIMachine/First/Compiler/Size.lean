module

public import GIMachine.First.Visible
public import GIReduce.Bound.Window.Width

@[expose] public section

/-!
# Serialized sizes of a Schreier cell

The transport list may contain repeated generators. The bound uses
the full list length of the literal Schreier construction, with no
compression assumption.
-/

namespace GI.RAM.First.Compiler

open GI.Faithful.Window.Closed GraphIso GraphIso.Cost GraphIso.TM

def requestSize (p x m : ℕ) :=
  x + (x + (p+1 + (x+1 + (m*(permSize p + permSize x + 1) + 1))))

def answerSize (p m : ℕ) := permSize p + (p+1 + (m*(permSize p+1)+1)) + 1

variable {p x : ℕ}

theorem column_size (g : Window.Table p × Window.Table x) :
    (ser Column (column g)).length ≤ permSize p + permSize x := by
  change (ser Ty.perm (PermData.ofPerm g.1) ++ ser Ty.perm (PermData.ofPerm g.2)).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (perm_size (PermData.valid_ofPerm g.1))
    (perm_size (PermData.valid_ofPerm g.2))

theorem columns_size (ps : List (Window.Table p × Window.Table x)) :
    (ser Columns (columns ps)).length ≤ ps.length * (permSize p + permSize x + 1) + 1 := by
  have hs := list_size Column (columns ps) (permSize p + permSize x) (by
    intro v hv
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
    exact column_size g)
  rw [columns,List.length_map] at hs
  exact hs

theorem request_size (ps : List (Window.Table p × Window.Table x)) (i j : Fin x) :
    (ser Input (input ps i j)).length ≤ requestSize p x ps.length := by
  change (ser .nat i.val ++ (ser .nat j.val ++ (ser .nat p ++
    (ser .nat x ++ ser Columns (columns ps))))).length ≤ _
  simp only [List.length_append]
  exact Nat.add_le_add ((nat_size _).trans i.isLt) (Nat.add_le_add ((nat_size _).trans j.isLt)
    (Nat.add_le_add (nat_size p) (Nat.add_le_add (nat_size x) (columns_size ps))))

theorem answer_size (r : Option (GeneratorCoset (Window.Table p))) (m : ℕ)
    (hl : ∀ z, r = some z → z.generators.length ≤ m) :
    (ser Output (answer r)).length ≤ answerSize p m := by
  cases r with
  | none => exact Nat.le_add_left 1 _
  | some z =>
    change (Sym.tag Tag.some :: (ser Ty.perm (PermData.ofPerm z.rep⁻¹) ++
      (ser .nat p ++ (ser Ty.gens (z.generators.map PermData.ofPerm) ++ [])))).length ≤ _
    rw [List.append_nil,List.length_cons,List.length_append,List.length_append]
    have hg := list_size Ty.perm (z.generators.map PermData.ofPerm) (permSize p) (by
      intro v hv
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
      exact perm_size (PermData.valid_ofPerm g))
    rw [List.length_map] at hg
    exact Nat.add_le_add_right
      (Nat.add_le_add (perm_size (PermData.valid_ofPerm _)) (Nat.add_le_add (nat_size p)
        (hg.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hl z rfl)) _)))) _

theorem combined_size (p x m : ℕ) :
    requestSize p x m + answerSize p (x*(2*m)) + 1 ≤ volume p x m ^ 4 := by
  unfold requestSize answerSize permSize volume
  ring_nf
  omega

theorem io (ps : List (Window.Table p × Window.Table x)) (i j : Fin x) :
    (ser Input (input ps i j)).length + (ser Output (answer (transport ps i j))).length + 1 ≤
      volume p x ps.length ^ 4 :=
  (Nat.add_le_add_right (Nat.add_le_add (request_size ps i j)
    (answer_size _ _ (transport_length ps i j))) 1).trans (combined_size _ _ _)

end GI.RAM.First.Compiler
