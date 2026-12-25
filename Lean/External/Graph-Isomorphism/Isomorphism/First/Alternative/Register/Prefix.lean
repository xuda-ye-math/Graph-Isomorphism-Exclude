module

public import Isomorphism.First.Alternative.Register.Single

@[expose] public section

/-!
# Constructing one registered column and preserving the remaining input

The program consumes just the degree and the two lists. It leaves
the coset records at the front of the input register, writes the full
one-slot vector to the output and releases all scratch registers.
-/

namespace GI.RAM.FrameTable.Single

variable {n : ℕ} (o : Fin n → Fin 1)
    (ps rs : List (Window.Table n)) (l : Fin 1 → List (Window.Table n × Window.Table n))

theorem singleton : vector l = true :: false :: wire (l 0) := by
  rw [vector_eq, firstWords_succ]
  rfl

def close : Program :=
  .seq (.op (.push 1 false)) (.seq (.op (.push 1 true))
    (.seq (.op (.pop 9)) (.seq (clear 8) (clear 11))))

theorem close_run (s : State) (hs : free s) (w v : Bits) :
    RunsTo close (((initialized o s v).set 0 w).set 1 (wire (l 0)))
      ((s.set 0 w).set 1 (vector l)) (6*n+11) := by
  let t := ((initialized o s v).set 0 w).set 1 (wire (l 0))
  let u := (Op.push 1 false).apply t
  let r := (Op.push 1 true).apply u
  let a := (Op.pop 9).apply r
  have he := (Executes.op t (.push 1 false)).seq ((Executes.op u (.push 1 true)).seq
    ((Executes.op r (.pop 9)).seq ((clear_exec a 8 (owners o) rfl).seq
    (clear_exec _ 11 (ones n) rfl))))
  simp (disch := decide) only [a,r,u,t,Op.cost,Op.apply,initialized,Window.set_order,
    State.set_here, State.set_other, State.set_set,List.tail_cons,ones_length] at he
  let out := (s.set 0 w).set 1 (true :: false :: wire (l 0))
  rw [State.set_eq _ (show out.reg 8 = [] from hs 8 (by decide) (by decide)),
    State.set_eq _ (show out.reg 9 = [] from hs 9 (by decide) (by decide)),
    State.set_eq _ (show out.reg 11 = [] from hs 11 (by decide) (by decide))] at he
  rw [singleton]
  simp (disch := decide) only [initialized,Window.set_order,State.set_set]
  exact he.within.mono (by rw [owner_word,List.length_append,Codec.nat_length,
    List.length_replicate]; omega)

def program := Program.seq start (.seq slot close)

def input (n : ℕ) (ps rs : List (Window.Table n)) (w : Bits) :=
  Codec.nat.put n ++ (packet ps rs ++ w)

theorem run (h : Represents o 0 ps rs (l 0)) (s : State) (hs : free s) (w : Bits)
    (hi : s.reg 0 = input n ps rs w) :
    RunsTo program s ((s.set 0 w).set 1 (vector l)) (4200*(input n ps rs w).length^3) := by
  let N := (input n ps rs w).length
  have hn : n+1 ≤ N := by simp only [N,input, List.length_append,Codec.nat_length]; omega
  let v := packet ps rs ++ w
  have hv : v.length ≤ 2*N := by
    change _ ≤ 2*(Codec.nat.put n ++ v).length
    simp only [List.length_append]
    omega
  have hc := initialized_room o s hs v hn
  have hr := represents_run h hc w rfl hv (hs 12 (by decide) (by decide))
    (hs 13 (by decide) (by decide)) (hs 14 (by decide) (by decide))
  have he := (start_run o s hs v hi).within.seq (hr.seq (close_run o l s hs w v))
  have hu := Nat.le_self_pow (by decide : 3 ≠ 0) N
  apply he.mono
  change _ ≤ 4200*N^3
  rw [mul_pow]
  omega

end GI.RAM.FrameTable.Single
