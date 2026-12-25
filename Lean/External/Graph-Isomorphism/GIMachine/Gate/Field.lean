module

public import GIMachine.Gate.Equal
public import GIMachine.Encoding.Access

@[expose] public section

/-!
# Reading a field during a Boolean test

The table and index are read-only. The field value is available to the
nested test in a new register. The exit path clears that register.
-/

namespace GI.RAM.Gate

def withField (table key dst : Nat) (g : Gate) : Gate :=
  around (.seq (copy key dst 6) (access table dst 4 5)) (clear dst) g

def fieldFee (len key value : Nat) := 19*len + 13*key + 2*value + 18

theorem holds_withField {s : State} {table key dst value : Nat} {g : Gate}
    {b : Bool} {fee : Nat}
    (hc : Scratch s) (ht : external table) (hk : external key) (hd : external dst)
    (htd : table ≠ dst) (hkd : key ≠ dst) (empty : s.reg dst = [])
    (xs : List Nat) (tail : Bits)
    (reg : s.reg table = fields xs ++ (Codec.nat.put value ++ tail))
    (index : s.reg key = ones xs.length)
    (hg : Holds g (s.set dst (ones value)) b fee) :
    Holds (withField table key dst g) s b (fieldFee (s.reg table).length xs.length value + fee) := by
  unfold external at ht hk hd
  have cp := copy_exec s (i := key) (j := dst) (k := 6) hkd (by omega) (by omega) hc.spare
  rw [index, empty, List.append_nil, ones_length] at cp
  let t := s.set dst (ones xs.length)
  have eq : t.reg table = s.reg table := State.set_other _ htd _
  have access : RunsTo (access table dst 4 5) t (t.set dst (ones value))
      (19 * (t.reg table).length + 11) :=
    access_exec t (by omega) (by omega) (by decide) (by omega) xs value tail
      (eq.trans reg) (State.set_here ..)
      ((State.set_other s (by omega) _).trans hc.first)
      ((State.set_other s (by omega) _).trans hc.second)
  rw [eq, show t.set dst (ones value) = s.set dst (ones value) by simp [t]] at access
  have clear := clear_exec (s.set dst (ones value)) dst _ (State.set_here ..)
  rw [State.set_set, s.set_eq empty, ones_length] at clear
  exact (Holds.around (cp.within.seq access) hg clear.within).mono (by unfold fieldFee; omega)

theorem fieldFee_mono {l l' k k' v v' : Nat} (hl : l ≤ l') (hk : k ≤ k') (hv : v ≤ v') :
    fieldFee l k v ≤ fieldFee l' k' v' := by
  unfold fieldFee
  omega

end GI.RAM.Gate
