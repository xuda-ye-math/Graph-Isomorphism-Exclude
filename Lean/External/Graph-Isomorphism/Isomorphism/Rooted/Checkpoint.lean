module

public import Isomorphism.Rooted.Run
public import Isomorphism.Rooted.Bounds.Entry
public import Isomorphism.Rooted.Scan.Correct

@[expose] public section

/-!
# The invariant at a layer boundary

Each checkpoint contains literal register contents and a proof that the
current mask and reply have the intended mathematical meanings. Its
three bounds are uniform in the number of rounds already executed.
-/

namespace GI.Graph.Rooted.Pair

open RAM RAM.Rooted Search

variable {n w d k m deg : ℕ} {G H : SimpleGraph (Fin n)} {a b : Fin n}
    {r t : Rows n} {saved : Bits} {f : StringSolver d}

structure Checkpoint (G H : SimpleGraph (Fin n)) (a b : Fin n) (w k : ℕ) where
  mask : Bits
  x : ℕ
  data : Bits
  rep : (view G H mask).Represents (U G H a b) (R G H a b) k (label G H a b)
  valid : rep.Valid w x data
  smallMask : mask.length ≤ cap n
  smallX : x ≤ cap n
  smallData : data.length ≤ cap n

namespace Checkpoint

noncomputable def seed (G H : SimpleGraph (Fin n)) (a b : Fin n) (hw : 1 ≤ w) :
    Checkpoint G H a b w 0 where
  mask := start n a.val b.val
  x := 0
  data := initial (view G H (start n a.val b.val)) a.val (n+b.val)
  rep := start_rep G H a b
  valid := initial_valid G H a b hw
  smallMask := (start_length _ _ _).trans (by unfold cap; omega)
  smallX := Nat.zero_le _
  smallData := (initial_length _ _ _).trans (by unfold cap; omega)

variable (c : Checkpoint G H a b w k)

def state (s : State) (j : ℕ) : State := frame s c.mask c.x c.data j

theorem ready (hd : 40 ≤ deg) (j : ℕ) (hj : j ≤ n) :
    RAM.Rooted.Ready deg (cap n) (c.state (input deg r t saved a b G H) j) :=
  frame_ready hd (input_ready hd) c.smallMask c.smallX c.smallData (by unfold cap; omega)

theorem packed (hd : 40 ≤ deg) (j : ℕ) :
    (c.state (input deg r t saved a b G H) j).reg deg = Codec.nat.put (internalDegree r t) := by
  simp only [state,frame,State.set_other _ (show deg ≠ 36 by omega),
    State.set_other _ (show deg ≠ 32 by omega),State.set_other _ (show deg ≠ 31 by omega),
    State.set_other _ (show deg ≠ 33 by omega),input_degree hd]

private theorem cast_valid {p q : Picture}
    {h : p.Represents (U G H a b) (R G H a b) k (label G H a b)}
    {g : q.Represents (U G H a b) (R G H a b) k (label G H a b)}
    {x : ℕ} {data : Bits} (e : q = p) (v : h.Valid w x data) : g.Valid w x data := by
  subst q
  exact v

theorem fresh_bound :
    (view G H c.mask).fresh.size * (view G H c.mask).fresh.size ≤ cap n := by
  have le : (view G H c.mask).fresh.size ≤ n+n := by
    rw [c.rep.fresh.size_eq,Nat.card_coe_set_eq]
    apply (Set.ncard_le_card _).trans
    rw [V,Nat.card_sum]
    exact Nat.add_le_add ((component_size _).trans (Nat.card_fin _).le)
      ((component_size _).trans (Nat.card_fin _).le)
  exact (Nat.mul_le_mul le le).trans (by unfold cap; omega)

theorem next (T : Trial G H a b w d m) (hf : Compressed f) :
    ∃ (q₁ q₂ q₃ : Request d) (z : Checkpoint G H a b w (k+1)),
      Round f (view G H c.mask) c.x c.data w q₁ q₂ q₃ ∧
      z.mask = advance (view G H c.mask) ∧
      z.x = (view G H c.mask).fresh.size * (view G H c.mask).fresh.size ∧
      z.data = replyBits q₃ (f q₃) := by
  obtain ⟨q₁,q₂,q₃,round,valid⟩ :=
    c.valid.round hf (T.gamma k) T.one T.volume (T.width k)
  let z : Checkpoint G H a b w (k+1) :=
    ⟨advance (view G H c.mask),_,replyBits q₃ (f q₃),
      advance_rep c.rep, cast_valid (advance_view G H _) valid,
      (advance_length _ _ _ _).trans (by unfold cap; omega), c.fresh_bound,
      (data_bound hf T.small round.fitThird).trans (by unfold cap; omega)⟩
  exact ⟨q₁,q₂,q₃,z,round,rfl,rfl,rfl⟩

end Checkpoint
end GI.Graph.Rooted.Pair
