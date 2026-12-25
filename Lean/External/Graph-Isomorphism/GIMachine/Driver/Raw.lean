module

public import GIMachine.Driver.Compile
public import GIMachine.Driver.Run

@[expose] public section

/-!
# A raw saved-word interface for local algorithms

The local routines leave the driver stack untouched. At a recursive
request they write one unframed word to a register. On resumption the
same word is back in that register. The generated code implements both
transfers and has at most quadratic overhead in the local bound.
-/

namespace GI.RAM.Driver

universe u v

variable {Q : Type u} {L : Faithful.Layout Q} {Reply : Q → Type v} {R : Registers}

inductive Raw (P : Buffer R) (B : Code) (ready : State → Prop) (wire : Wire Reply)
    (x : Q) (f : ∀ y : L.Child x, Reply y.val) :
    Query (fun y : L.Child x => Reply y.val) (Reply x) → Entry → ℕ → Prop where
  | done {e : Entry} {a : Reply x} {n : ℕ}
      (emit : ∀ s, ready s → s.reg R.mode = [] → ∀ tail,
        RunsTo (e.body B) (P.input s tail e)
          (R.returned s (wire.response x a) tail) n) :
      Raw P B ready wire x f (.done a) e (e.ticks+n)
  | charge {e : Entry} {q n} (w : ℕ) (next : Raw P B ready wire x f q e n) :
      Raw P B ready wire x f (.charge w q) e n
  | ask {e : Entry} {y : L.Child x}
      {k : Reply y.val → Query (fun z : L.Child x => Reply z.val) (Reply x)}
      {saved : Bits} {n m : ℕ}
      (emit : ∀ s, ready s → s.reg R.mode = [] → ∀ tail,
        RunsTo (e.body B) (P.input s tail e) (P.child s tail (wire.request y.val) saved) n)
      (next : Raw P B ready wire x f (k (f y))
        (.resume (wire.response y.val (f y)) saved) m) :
      Raw P B ready wire x f (.ask y k) e (e.ticks+n+m)

private theorem interval_cost (e : Entry) (n U : ℕ) :
    e.ticks + (n + 33*U + 19) ≤ (33*U+20) * (e.ticks+n) := by
  have hp : 0 < e.ticks + n := by cases e <;> simp [Entry.ticks]
  have h := Nat.le_mul_of_pos_right (33*U+19) hp
  rw [show 33*U+20 = (33*U+19)+1 from rfl, Nat.add_mul, Nat.one_mul]
  omega

variable {P : Buffer R} {B : Code} {ready : State → Prop} {wire : Wire Reply} {x : Q}
    {f : ∀ y : L.Child x, Reply y.val} {p : Query (fun y : L.Child x => Reply y.val) (Reply x)}
    {e : Entry} {n : ℕ}

theorem Raw.compiled (hp : Raw P B ready wire x f p e n)
    (clean : ∀ s, ready s → P.clean s) (U : ℕ)
    (bound : ∀ s, ready s → s.reg R.mode = [] → e.bytes + n ≤ U) :
    ∃ m, Intervals R (P.compile B) ready wire x f p e m ∧ m ≤ (33*U+20)*n := by
  induction hp with
  | @done e a n emit =>
    refine ⟨_, .done (n := n+33*U+19) ?_, interval_cost e n U⟩
    intro s hs hm tail
    have hu := bound s hs hm
    exact Buffer.return_step (clean s hs) (by omega) (emit s hs hm tail)
  | charge w _ ih =>
    obtain ⟨m,run,price⟩ := ih bound
    exact ⟨m,.charge w run,price⟩
  | @ask e y k saved n m emit next ih =>
    obtain ⟨j,run,price⟩ := ih (by
      intro s hs hm
      have hu := bound s hs hm
      have hw := P.growth (clean s hs) (emit s hs hm [])
      simp only [Entry.bytes]
      omega)
    refine ⟨_, .ask (n := n+33*U+19) ?_ run, ?_⟩
    · intro s hs hm tail
      have hu := bound s hs hm
      exact Buffer.child_step (clean s hs) (by omega) (emit s hs hm tail)
    · rw [Nat.mul_add _ (e.ticks+n)]
      exact Nat.add_le_add (interval_cost e n U) price

def RawLocal (P : Buffer R) (B : Code) (ready : State → Prop) (wire : Wire Reply)
    (valid : ∀ x, Reply x → Prop) (D : Faithful.Driver L Reply) (A k : ℕ) : Prop :=
  ∀ (x : Q) (f : ∀ y : L.Child x, Reply y.val), (∀ y, valid y.val (f y)) →
    ∃ n, Raw P B ready wire x f (D.step x) (.start (wire.request x)) n ∧
      n ≤ A * (L.degree x + 2 + L.sc.d + (D.step x).localCost f)^k

theorem RawLocal.compile {D : Faithful.Driver L Reply} {A k : ℕ} {valid : ∀ x, Reply x → Prop}
    (loc : RawLocal P B ready wire valid D A k) (clean : ∀ s, ready s → P.clean s) :
    Local R (P.compile B) ready wire valid D ((33*A+20)*A) (k+k) := by
  intro x f hf
  obtain ⟨n,raw,hn⟩ := loc x f hf
  obtain ⟨m,run,price⟩ := raw.compiled clean n (fun _ _ _ => by simp [Entry.bytes])
  refine ⟨m,run,price.trans ?_⟩
  let Z := L.degree x + 2 + L.sc.d + (D.step x).localCost f
  have hp : 1 ≤ Z^k := Nat.one_le_pow _ _ (by unfold Z; omega)
  have hb : 33*n + 20 ≤ (33*A+20)*Z^k := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hn) (Nat.le_mul_of_pos_right _ hp)
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul hb hn

end GI.RAM.Driver
