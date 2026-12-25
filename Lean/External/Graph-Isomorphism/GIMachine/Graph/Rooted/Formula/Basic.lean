module

public import GIMachine.Driver.Growth
public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# Polynomial-time formulas for the finite bit machine

A context interprets named input ports on a space of instances. A word
formula delivers one fixed finite program for every static register layout.
It prepends its value to an arbitrary suffix, restores every other register
and preserves all memory. Work depends only on a bound on the input lengths.
-/

namespace GI.RAM.Formula

/-- A numerical majorant, uniform over all inputs of each size. -/
def Poly (b : ℕ → ℕ) : Prop := ∃ A k : ℕ, ∀ n, b n ≤ A * (n+1)^k

namespace Poly

variable {b c : ℕ → ℕ}

theorem const (a : ℕ) : Poly (fun _ => a) := ⟨a, 0, by simp⟩

theorem input : Poly (fun n => n) := ⟨1, 1, by simp⟩

theorem add (hb : Poly b) (hc : Poly c) : Poly (fun n => b n + c n) := by
  obtain ⟨A, k, h⟩ := hb
  obtain ⟨B, l, g⟩ := hc
  refine ⟨A+B, max k l, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((h n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left k l))))
    ((g n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right k l))))

theorem mul (hb : Poly b) (hc : Poly c) : Poly (fun n => b n * c n) := by
  obtain ⟨A, k, h⟩ := hb
  obtain ⟨B, l, g⟩ := hc
  refine ⟨A*B, k+l, fun n => ?_⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (h n) (g n)

theorem comp (hb : Poly b) (hc : Poly c) : Poly (fun n => b (c n)) := by
  obtain ⟨A, k, h⟩ := hb
  obtain ⟨B, l, g⟩ := hc.add (const 1)
  refine ⟨A*B^k, l*k, fun n => ?_⟩
  rw [Nat.pow_mul, Nat.mul_assoc, ← Nat.mul_pow]
  exact (h (c n)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (g n) _))

end Poly

variable {α β γ : Type}

/-- A port's interpretation can depend on the instance, but its register
number, chosen later, is fixed for a whole program. -/
structure Context (α : Type) where
  Key : Type
  val : Key → α → Bits

def Context.reindex (Γ : Context α) (e : β → α) : Context β :=
  ⟨Γ.Key, fun i x => Γ.val i (e x)⟩

@[simp] theorem Context.reindex_id (Γ : Context α) : Γ.reindex id = Γ := rfl

theorem Context.reindex_comp (Γ : Context α) (e : β → α) (d : γ → β) :
    (Γ.reindex e).reindex d = Γ.reindex (e ∘ d) := rfl

/-- Extend the context with one temporary word. -/
def Context.adjoin (Γ : Context α) (f : α → Bits) : Context α :=
  ⟨Option Γ.Key, fun i => match i with
    | none => f
    | some j => Γ.val j⟩

/-- A loop index is zero-based to the consumer. Its counter is one-based. -/
def Context.bind (Γ : Context α) : Context (α × ℕ) :=
  (Γ.reindex Prod.fst).adjoin (fun x => ones (x.2+1))

/-- All registers starting at `base` are available for temporary storage. -/
structure Layout (Γ : Context α) where
  reg : Γ.Key → ℕ
  dst : ℕ
  base : ℕ
  below : ∀ i, reg i < base
  output : dst < base
  apart : ∀ i, reg i ≠ dst

variable {Γ : Context α} {Δ : Context β} {f g : α → Bits} {m n : α → ℕ}

structure Ready (L : Layout Γ) (s : State) (x : α) (size : ℕ) : Prop where
  read : ∀ i, s.reg (L.reg i) = Γ.val i x
  bound : ∀ i, (Γ.val i x).length ≤ size
  free : ∀ j, L.base ≤ j → s.reg j = []

/-- Programs exist before quantification over states, inputs and size bounds. -/
def Word (Γ : Context α) (f : α → Bits) : Prop :=
  ∀ L : Layout Γ, ∃ (p : Program) (b : ℕ → ℕ), Poly b ∧
    ∀ (s : State) (x : α) (size : ℕ), Ready L s x size →
      RunsTo p s (s.set L.dst (f x ++ s.reg L.dst)) (b size)

/-- Naturals in scratch registers use one bit per unit, without a marker. -/
def Num (Γ : Context α) (f : α → ℕ) : Prop := Word Γ (fun x => ones (f x))

theorem Word.compile (h : Word Γ f) (r : Γ.Key → ℕ) (dst base : ℕ)
    (hr : ∀ i, r i < base) (hd : dst < base) (hsep : ∀ i, r i ≠ dst) :
    ∃ p : Program, ∃ A k : ℕ, ∀ (s : State) (x : α) (n : ℕ),
      (∀ i, s.reg (r i) = Γ.val i x) → (∀ i, (Γ.val i x).length ≤ n) →
      (∀ j, base ≤ j → s.reg j = []) →
      RunsTo p s (s.set dst (f x ++ s.reg dst)) (A*(n+1)^k) := by
  obtain ⟨p, _, ⟨A, k, price⟩, run⟩ := h ⟨r, dst, base, hr, hd, hsep⟩
  exact ⟨p, A, k, fun s x n hi hb hf => (run s x n ⟨hi, hb, hf⟩).mono (price n)⟩

theorem Word.congr (h : Word Γ f) (e : ∀ x, f x = g x) : Word Γ g := funext e ▸ h

theorem Num.congr (h : Num Γ m) (e : ∀ x, m x = n x) : Num Γ n := funext e ▸ h

theorem Num.ones (h : Num Γ n) : Word Γ (fun x => RAM.ones (n x)) := h

/-- Weakening, renaming and substitution of semantic parameters. -/
theorem Word.pull (h : Word Γ f) (e : β → α) (ι : Γ.Key → Δ.Key)
    (he : ∀ i x, Δ.val (ι i) x = Γ.val i (e x)) : Word Δ (fun x => f (e x)) := by
  intro L
  obtain ⟨p, b, hb, run⟩ := h ⟨fun i => L.reg (ι i), L.dst, L.base,
    fun i => L.below (ι i), L.output, fun i => L.apart (ι i)⟩
  refine ⟨p, b, hb, fun s x t a => run s (e x) t ⟨?_, ?_, a.free⟩⟩
  · exact fun i => (a.read (ι i)).trans (he i x)
  · exact fun i => by rw [← he]; exact a.bound _

theorem Num.pull (h : Num Γ n) (e : β → α) (ι : Γ.Key → Δ.Key)
    (he : ∀ i x, Δ.val (ι i) x = Γ.val i (e x)) : Num Δ (fun x => n (e x)) :=
  h.ones.pull e ι he

theorem Word.reindex (h : Word Γ f) (e : β → α) : Word (Γ.reindex e) (f ∘ e) :=
  h.pull e (fun i => i) (fun _ _ => rfl)

theorem Num.reindex (h : Num Γ n) (e : β → α) : Num (Γ.reindex e) (n ∘ e) :=
  h.ones.reindex e

theorem Word.lift (h : Word Γ f) : Word Γ.bind (fun x => f x.1) :=
  h.pull Prod.fst some (fun _ _ => rfl)

theorem Num.lift (h : Num Γ n) : Num Γ.bind (fun x => n x.1) := h.ones.lift

theorem Word.input (Γ : Context α) (i : Γ.Key) : Word Γ (Γ.val i) := by
  intro L
  refine ⟨copy (L.reg i) L.dst L.base, _, ((Poly.const 13).mul Poly.input).add (Poly.const 3), ?_⟩
  intro s x t a
  have run := copy_exec s (L.apart i) (L.below i).ne L.output.ne (a.free _ le_rfl)
  rw [a.read i] at run
  exact run.within.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _ (a.bound i)) _)

theorem Word.append (hf : Word Γ f) (hg : Word Γ g) :
    Word Γ (fun x => f x ++ g x) := by
  intro L
  obtain ⟨p, b, hb, left⟩ := hf L
  obtain ⟨q, c, hc, right⟩ := hg L
  refine ⟨.seq q p, _, ((Poly.const 1).add hc).add hb, ?_⟩
  intro s x t a
  have ready : Ready L (s.set L.dst (g x ++ s.reg L.dst)) x t :=
    ⟨fun i => (s.set_other (L.apart i) _).trans (a.read i), a.bound,
      fun j hj => (s.set_other (L.output.trans_le hj).ne' _).trans (a.free j hj)⟩
  have run := (right s x t a).seq (left _ x t ready)
  rw [State.set_here, State.set_set, ← List.append_assoc] at run
  exact run

theorem Word.bit (Γ : Context α) (d : Bool) : Word Γ (fun _ => [d]) := by
  intro L
  exact ⟨.op (.push L.dst d), _, Poly.const 1, fun s _ _ _ => (Executes.op s _).within⟩

theorem Word.const (Γ : Context α) (w : Bits) : Word Γ (fun _ => w) := by
  induction w with
  | nil =>
    intro L
    refine ⟨.skip, _, Poly.const 1, fun s _ _ _ => ?_⟩
    rw [List.nil_append, State.set_id]
    exact (Executes.skip s).within
  | cons d _ ih => exact (Word.bit Γ d).append ih

theorem Num.const (Γ : Context α) (k : ℕ) : Num Γ (fun _ => k) :=
  Word.const Γ (RAM.ones k)

theorem Num.add (hm : Num Γ m) (hn : Num Γ n) : Num Γ (fun x => m x + n x) :=
  (hm.ones.append hn.ones).congr (fun _ => (ones_add ..).symm)

theorem Num.put (hn : Num Γ n) : Word Γ (fun x => Codec.nat.put (n x)) :=
  hn.ones.append (Word.bit Γ false)

end GI.RAM.Formula
