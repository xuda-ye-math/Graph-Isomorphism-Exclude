module

public import GIMachine.Graph.Controller.Prepare
public import GIMachine.Link

@[expose] public section

/-!
# Dispatch on the computed maximum degree

The first arm is a complete finite computation with an empty service log.
The second arm gives the caller the intact input and the degree field,
returning its service log without modification.
-/

namespace GI.RAM.GraphControl

variable {Q : Type*} {port : Q → State → State → Prop} {n i : ℕ}

/-- Zero degree only needs the identity. Otherwise invoke the traversal. -/
def dispatch (i : ℕ) (body : Block) : Block :=
  .seq (.basic inspect)
    (.branch (.empty 1) (.basic edgeless) (.seq (.basic (prepare i)) body))

def overhead (n len : ℕ) := 69*len + 13*n^2 + 30*n + 180

theorem no_edges {r t : Rows n} (h : actualDegree r t = 0) (body : Block) :
    ∃ final work,
      Block.Eval port (dispatch i body) (State.initial (encodeInput r t)) final work [] ∧
      final.reg 1 = (Codec.answer n).put (some (Equiv.refl _)) ∧
      work ≤ overhead n (encodeInput r t).length := by
  obtain ⟨k, scan, hk⟩ := inspect_run r t
  rw [h, ones_zero, State.set_eq _ (show (State.initial (encodeInput r t)).reg 1 = [] from rfl)] at scan
  obtain ⟨final, done, out⟩ := edgeless_exec r t
  refine ⟨final, _, .seq (.basic scan) (.branch (.basic done)), out, ?_⟩
  unfold overhead identityCost
  have := entryCost_le n
  omega

theorem with_edges {r t : Rows n} {G H : SimpleGraph (Fin n)}
    (hi : i ≠ 0) (hi' : i ≠ 1) (hr : Presents r G) (ht : Presents t H)
    (hd : 0 < actualDegree r t) {body : Block} {final : State} {work : ℕ} {qs : List Q}
    (b : Block.Eval port body (start i r t) final work qs) :
    ∃ cost, Block.Eval port (dispatch i body) (State.initial (encodeInput r t)) final cost qs ∧
      cost ≤ overhead n (encodeInput r t).length + work := by
  obtain ⟨k, scan, hk⟩ := inspect_run r t
  let s := (State.initial (encodeInput r t)).set 1 (ones (actualDegree r t))
  have test : (Test.empty 1).eval s = false := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    simp [Test.eval, s, ha, ones_succ]
  have cont := Block.Eval.seq (.basic (prepare_exec hi hi' r t)) b
  refine ⟨1+k+(1+(1+(133+5*internalDegree r t)+work)), .seq (.basic scan) (.branch ?_), ?_⟩
  · simpa only [s, test, Bool.false_eq_true, ↓reduceIte, List.nil_append] using cont
  · have := internalDegree_le hr ht
    unfold overhead
    omega

theorem dispatch_cost {r t : Rows n} {G H : SimpleGraph (Fin n)}
    (hr : Presents r G) (ht : Presents t H)
    {work A k : ℕ} {out : Bits}
    (hw : work ≤ overhead n (encodeInput r t).length + A * (n+2)^k)
    (ho : out.length ≤ (n+1)^2 + 1) :
    (encodeInput r t).length + work + out.length ≤ (256+A) * (n+2)^(max 3 k) := by
  have len := GraphEncoding.length_le (G := G) (H := H) ⟨r,t,hr,ht,rfl⟩
  rw [add_mul]
  apply le_trans _ (Nat.add_le_add
    (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left 3 k)))
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right 3 k))))
  have poly : 70*(3*(n+1)^3) + 13*n^2 + 30*n + 180 + ((n+1)^2+1) ≤
      256*(n+2)^3 := by ring_nf; omega
  unfold overhead at hw
  omega

end GI.RAM.GraphControl
