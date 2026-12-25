module

public import GIMachine.Graph.Controller.Inspect
public import GIMachine.Graph.Edgeless

@[expose] public section

/-!
# Preparing the internal degree and recognizing an edgeless input

The test uses the raw counter. Only the branch with an edge needs
to put the degree with floor five into a service register.
-/

namespace GI.RAM.GraphControl

variable {n i : ℕ}

def floorDegree : Program := .seq (literal 2 (ones 5)) (maximum 2 1 3 4)

theorem floorDegree_exec (w : Bits) (a : ℕ) :
    Executes floorDegree ((State.initial w).set 1 (ones a))
      ((State.initial w).set 1 (ones (max 5 a))) 129 := by
  let s := (State.initial w).set 1 (ones a)
  have l := literal_exec 2 (ones 5) s
  rw [show s.reg 2 = [] from rfl, List.append_nil, ones_length] at l
  have h := l.seq (maximum_exec _ (i := 2) (j := 1) (k := 3) (l := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) 5 a rfl rfl rfl rfl)
  rw [State.set_set, s.set_eq (show s.reg 2 = [] from rfl)] at h
  unfold s at h
  rw [State.set_set] at h
  exact h

def prepare (i : ℕ) : Program := .seq floorDegree (prependUnary 1 i)

/-- Entry state of the traversal. The caller picks the degree register. -/
def start (i : ℕ) (r t : Rows n) : State :=
  (State.initial (encodeInput r t)).set i (Codec.nat.put (internalDegree r t))

theorem prepare_exec (hi : i ≠ 0) (hi' : i ≠ 1) (r t : Rows n) :
    Executes (prepare i) ((State.initial (encodeInput r t)).set 1 (ones (actualDegree r t)))
      (start i r t) (133 + 5 * internalDegree r t) := by
  let s := State.initial (encodeInput r t)
  have h := (floorDegree_exec (encodeInput r t) (actualDegree r t)).seq
    (prependUnary_exec _ hi'.symm (internalDegree r t) (State.set_here ..))
  have empty : s.reg i = [] := by simp [s, State.initial, hi]
  rw [State.set_other _ hi', empty, List.append_nil, State.set_set,
    s.set_eq (show s.reg 1 = [] from rfl)] at h
  rw [show 133 + 5 * internalDegree r t = 1 + 129 + (5 * internalDegree r t + 3) by omega]
  exact h

theorem internalDegree_le {r t : Rows n} {G H : SimpleGraph (Fin n)}
    (hr : Presents r G) (ht : Presents t H) : internalDegree r t ≤ n + 5 := by
  have h : actualDegree r t ≤ n :=
    (actualDegree_le_iff hr ht _).mpr
      ⟨fun _ => (Set.ncard_le_card _).trans (by simp),
       fun _ => (Set.ncard_le_card _).trans (by simp)⟩
  unfold internalDegree
  omega

theorem edgeless_exec (r t : Rows n) :
    ∃ final, Executes edgeless (State.initial (encodeInput r t)) final
      (1 + (4*n+3) + identityCost n) ∧
        final.reg 1 = (Codec.answer n).put (some (Equiv.refl _)) := by
  have h := (readUnary_exec (State.initial (encodeInput r t)) (show 0 ≠ 2 by decide)
    n ((Codec.rowPair n).put (r,t)) rfl).seq
      (emitIdentity_exec _ n (by simp [State.initial]) (by simp [State.initial])
        (by simp [State.initial]))
  exact ⟨_, h, by simp [State.initial]⟩

end GI.RAM.GraphControl
