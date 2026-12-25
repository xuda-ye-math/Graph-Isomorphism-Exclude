module

public import Isomorphism.First.Alternative.Candidate.Loop

@[expose] public section

/-!
# Arbitrarily many direct proposals before the next recursive call

A prefix can be extended by one proposal and one direct answer.
It preserves all later continuation costs additively, so a series
of rejections does not multiply the price of the remaining work.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate

open GI.RAM GI.RAM.Driver GI.Graph.FirstPlans.Alternative.Direct GI.Faithful.Window

def Emits (k d : ℕ) (B : Code) (e : Entry) (out : State → Bits → State) (n : ℕ) : Prop :=
  ∀ s, (inner k).prepared d s → ∀ tail,
    RunsTo (e.body B) ((buffer k).input s tail e) (out s tail) n

def Prefix (k d : ℕ) (B : Code) (first e : Entry) (a : ℕ) : Prop :=
  ∀ s, (inner k).prepared d s → ∀ tail u t i j,
    RunsTo (e.body B) ((buffer k).input s tail e) u i →
    RunsTo (loop k B) u t j →
    RunsTo (first.body (resolved k B)) ((buffer k).input s tail first) t (a+i+j)

namespace Prefix

variable {k d : ℕ} {B : Code} {first e : Entry} {a n N : ℕ}

theorem start (k d : ℕ) (B : Code) (e : Entry) : Prefix k d B e e 1 := by
  intro s _ tail u t i j h g
  have he : e.body (resolved k B) = .seq (e.body B) (loop k B) := by cases e <;> rfl
  rw [he]
  exact h.seq g

variable (hp : Prefix k d B first e a)

include hp

theorem done {word : Bits}
    (emit : Emits k d B e (fun s tail => registers.returned s word tail) n) :
    Emits k d (resolved k B) first (fun s tail => registers.returned s word tail) (a+n+1) :=
  fun s hs tail => hp s hs tail _ _ _ _ (emit s hs tail)
    (Executes.loop_stop (return_stop s hs tail word)).within

theorem admitted_step (x y : Faithful.Input d) (rest : Bits)
    (hx : x.degree+1 ≤ N) (hy : y.degree+1 ≤ N) (ht : y.degree^4 ≤ x.degree^3)
    (emit : Emits k d B e (fun s tail =>
      pending k s tail y.payload.encode (saved x.degree rest)) n) :
    Emits k d (resolved k B) first (fun s tail =>
      (buffer k).child s tail y.payload.encode (saved x.degree rest)) (a+n+fee k N) :=
  fun s hs tail => hp s hs tail _ _ _ _ (emit s hs tail)
    (admitted B y s hs tail x.degree rest hx hy ht)

theorem reject (b : ℕ) (x y : Faithful.Input d) (rest : Bits)
    (hx : x.degree+1 ≤ N) (ht : ¬ y.degree^4 ≤ x.degree^3)
    (hv : (Faithful.Window.apply Bridge.algorithm b y).2 ≤ N)
    (emit : Emits k d B e (fun s tail =>
      pending k s tail y.payload.encode (saved x.degree rest)) n) :
    Prefix k d B first (.resume (y.encodeReply (Faithful.Window.apply Bridge.algorithm b y).1)
      (saved x.degree rest)) (a+n+fee k N) := by
  intro s hs tail u t i j h g
  have hy : y.degree + 1 ≤ N := (Nat.le_succ _).trans
    ((Actual.degree_add_two y).trans ((Actual.size_le Bridge.algorithm b y).trans hv))
  have hl := rejected B b y s hs tail x.degree rest hx hy ht hv h g
  exact (hp s hs tail _ _ _ _ (emit s hs tail) hl).mono (by omega)

end Prefix

end GI.Graph.FirstPlans.Alternative.Candidate
