module

public import Isomorphism.First.Alternative.Register.Initial

@[expose] public section

/-!
# A one-slot register from an unframed payload

A whole cover needs no precomputed ownership vector. The degree
header determines every label. This module reads the header, creates
those labels and the unique slot key, then runs on the original list
prefix with any trailing word.
-/

namespace GI.RAM.FrameTable.Single

variable {n : ℕ} (o : Fin n → Fin 1)

private theorem fields_zero (n : ℕ) : fields (List.replicate n 0) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.replicate_succ, fields_cons, ih]; rfl

theorem owner_word : owners o = Codec.nat.put n ++ List.replicate n false := by
  have hk : (fun z => (o z).val) = (fun _ => 0) := by
    funext z
    exact congrArg Fin.val (Subsingleton.elim (o z) 0)
  rw [owners,hk,List.ofFn_const,fields_cons]
  rw [fields_zero]

def pad : Program := .loop (.nonempty 2) (.seq (.op (.push 8 false)) (.op (.pop 2)))

theorem pad_exec (s : State) (hi : s.reg 2 = ones n) :
    Executes pad s ((s.set 2 []).set 8 (List.replicate n false ++ s.reg 8)) (4*n+1) := by
  induction n generalizing s with
  | zero =>
    simp only [ones_zero] at hi
    rw [s.set_eq hi, List.replicate_zero, List.nil_append, State.set_id]
    exact .loop_stop (by simp [Test.eval, hi])
  | succ n ih =>
    rw [ones_succ] at hi
    let t := s.set 8 (false :: s.reg 8)
    have hp : Executes (.op (.pop 2)) t (t.set 2 (ones n)) 1 := by
      simpa [Op.apply, Op.cost, t, hi] using Executes.op t (.pop 2)
    have he := Executes.loop_step (b := .nonempty 2) (by simp [Test.eval,hi])
      ((Executes.op s (.push 8 false)).seq hp) (ih _ (State.set_here ..))
    simp only [Op.cost,t,State.set_set,State.set_here,
      State.swap_set _ (show 8 ≠ 2 by decide)] at he
    rw [List.replicate_add,List.append_assoc,show 4*(n+1)+1 = 1+(1+1+1)+(4*n+1) by omega]
    exact he

def labels := Program.seq loadCount (.seq pad (.seq loadCount (prependUnary 2 8)))

theorem labels_exec (s : State) (hn : s.reg 11 = ones n) (h₂ : s.reg 2 = [])
    (h₄ : s.reg 4 = []) (h₈ : s.reg 8 = []) :
    Executes labels s (s.set 8 (owners o)) (35*n+13) := by
  have hp := pad_exec (s.set 2 (ones n)) (n := n) (State.set_here ..)
  rw [State.set_set, State.set_eq _ h₂, State.set_other _ (show 8 ≠ 2 by decide),h₈,
    List.append_nil] at hp
  have hc := loadCount_run (s.set 8 (List.replicate n false)) hn h₂ h₄
  have hw := prependUnary_exec ((s.set 8 (List.replicate n false)).set 2 (ones n))
    (show 2 ≠ 8 by decide) n (State.set_here ..)
  rw [State.set_set,State.set_eq _ (show (s.set 8 (List.replicate n false)).reg 2 = [] from h₂),
    State.set_other _ (show 8 ≠ 2 by decide), State.set_here, State.set_set, ← owner_word o] at hw
  have he := (loadCount_run s hn h₂ h₄).seq (hp.seq (hc.seq hw))
  rw [show 35*n+13 = 1+(13*n+3)+(1+(4*n+1)+(1+(13*n+3)+(5*n+3))) by omega]
  exact he

def start := Program.seq (readUnary 0 11) (.seq labels (.op (.push 9 false)))

def initialized (s : State) (w : Bits) : State :=
  (((s.set 0 w).set 11 (ones n)).set 8 (owners o)).set 9 [false]

def free (s : State) := ∀ i, 1 ≤ i → i ≤ 14 → s.reg i = []

theorem start_run (s : State) (hs : free s) (w : Bits) (hi : s.reg 0 = Codec.nat.put n ++ w) :
    Executes start s (initialized o s w) (39*n+19) := by
  have hr := readUnary_exec s (show 0 ≠ 11 by decide) _ _ hi
  rw [hs 11 (by decide) (by decide),List.append_nil] at hr
  have hl := labels_exec o ((s.set 0 w).set 11 (ones n)) (State.set_here ..)
    (hs 2 (by decide) (by decide)) (hs 4 (by decide) (by decide)) (hs 8 (by decide) (by decide))
  have he := hr.seq (hl.seq (Executes.op _ (.push 9 false)))
  simp (disch := decide) only [Op.cost,Op.apply,State.set_other,hs 9 (by decide) (by decide)] at he
  rw [show 39*n+19 = 1+(4*n+3)+(1+(35*n+13)+1) by omega]
  exact he

theorem initialized_room (s : State) (hs : free s) (w : Bits) {N : ℕ} (hn : n+1 ≤ N) :
    Room o 0 (2*N) (initialized o s w) := by
  refine ⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩,rfl,rfl,rfl,by omega,by omega,?_⟩
  all_goals first | exact hs _ (by decide) (by decide) |
    (rw [owner_word, List.length_append, Codec.nat_length, List.length_replicate]; omega)

end GI.RAM.FrameTable.Single
