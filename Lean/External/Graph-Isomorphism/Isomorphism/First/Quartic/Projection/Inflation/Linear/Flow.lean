module

public import Isomorphism.First.Quartic.Projection.Ordinary
public import GIMachine.First.Restrict.Single
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Composing single-word programs under a common external bound

Any larger bound is accepted. For a sequential composition the original
bound plus the first program's time suffices to cover its output.
The current degree lives in register 26 throughout the computation.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear

open Formula

variable {α β : Type} {k : ℕ} {d C : α → ℕ} {x y z : α → Bits}

def Flow (k : ℕ) (d C : α → ℕ) (x y : α → Bits) : Prop :=
  ∃ (p : Program) (f : ℕ → ℕ), Poly f ∧
    ∀ a n, C a ≤ n → (x a).length ≤ n → ∀ s : State,
      s.reg 26 = Codec.nat.put (d a) → Clean k s →
      RunsTo p (s.set 0 (x a)) (s.set 0 (y a)) (f n)

namespace Flow

theorem pull (h : Flow k d C x y) (e : β → α) :
    Flow k (d ∘ e) (C ∘ e) (x ∘ e) (y ∘ e) := by
  obtain ⟨p,f,hf,h⟩ := h
  exact ⟨p,f,hf,fun a => h (e a)⟩

theorem congr (h : Flow k d C x y) {u v : α → Bits}
    (hx : ∀ a, x a = u a) (hy : ∀ a, y a = v a) : Flow k d C u v :=
  (funext hx) ▸ (funext hy) ▸ h

theorem seq (h : Flow k d C x y) (g : Flow k d C y z) : Flow k d C x z := by
  obtain ⟨p,f,hf,h⟩ := h
  obtain ⟨q,j,hj,g⟩ := g
  refine ⟨.seq p q,_,((Poly.const 1).add hf).add (hj.comp (Poly.input.add hf)),?_⟩
  intro a n hn hx s hd hs
  have r := h a n hn hx s hd hs
  have b := Driver.register_length r 0
  rw [State.set_here,State.set_here] at b
  exact r.seq (g a (n+f n) (hn.trans (Nat.le_add_right _ _))
    (b.trans (Nat.add_le_add_right hx _)) s hd hs)

theorem word (h : Word (First.Restrict.single x) y) : Flow k d C x y := by
  obtain ⟨p,f,hf,h⟩ := h.assign (fun _ => 0) (dst := 0) (base := 33+k)
    (fun _ => by omega) (by omega)
  refine ⟨p,f,hf,?_⟩
  intro a n _ hx s _ hs
  have r := h (s.set 0 (x a)) a n (fun _ => State.set_here ..)
    (fun _ => hx) (by rw [State.set_here]; exact hx)
    (fun i hi => (s.set_other (by omega : i ≠ 0) _).trans (hs i (.inr hi)))
  rwa [State.set_set] at r

theorem identity (x : α → Bits) : Flow k d C x x :=
  word (First.Restrict.input x)

def tagged (b : α → Bool) (x : α → Bits) (a : α) := b a :: x a

def Only (k : ℕ) (d C : α → ℕ) (b : α → Bool) (v : Bool) (x y : α → Bits) :=
  Flow k (fun a : {a // b a = v} => d a.val) (fun a => C a.val)
    (fun a => x a.val) (fun a => y a.val)

theorem branch (b : α → Bool) (yes : Only k d C b true x y) (no : Only k d C b false x y) :
    Flow k d C (tagged b x) y := by
  obtain ⟨p,f,hf,h⟩ := yes
  obtain ⟨q,g,hg,u⟩ := no
  refine ⟨.branch (.top 0) (.seq (.op (.pop 0)) p) (.seq (.op (.pop 0)) q),_,
    ((Poly.const 3).add hf).add hg,?_⟩
  intro a n hn hx s hd hs
  have hv : (x a).length ≤ n := (Nat.le_succ _).trans hx
  unfold tagged
  cases he : b a with
  | false =>
    exact (RunsTo.choose_no (b := .top 0) (by simp [Test.eval])
      ((pop s false (x a)).seq (u ⟨a,he⟩ n hn hv s hd hs))).mono (by omega)
  | true =>
    exact (RunsTo.choose_yes (b := .top 0) (by simp [Test.eval])
      ((pop s true (x a)).seq (h ⟨a,he⟩ n hn hv s hd hs))).mono (by omega)

end Flow
end GI.RAM.QuarticProjection.Inflation.Linear
