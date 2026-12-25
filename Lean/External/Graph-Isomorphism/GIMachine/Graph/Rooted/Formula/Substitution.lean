module

public import GIMachine.Graph.Rooted.Formula.Arithmetic

@[expose] public section

/-!
# Moving expressions under binders

A computed natural can replace a loop variable even when the body
mentions that variable many times. The temporary is allocated once,
read by the body, and reclaimed before the caller continues.
-/

namespace GI.RAM.Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β}
variable {e : β → α} {n : α → ℕ}

/-- Inclusion of named inputs, with their meanings unchanged. -/
structure Inclusion (Γ : Context α) (Δ : Context β) (e : β → α) where
  port : Γ.Key → Δ.Key
  value : ∀ i x, Δ.val (port i) x = Γ.val i (e x)

def Inclusion.lift (Γ : Context α) : Inclusion Γ Γ.bind Prod.fst :=
  ⟨some, fun _ _ => rfl⟩

def Inclusion.bind (h : Inclusion Γ Δ e) :
    Inclusion Γ.bind Δ.bind (fun z => (e z.1, z.2)) :=
  ⟨Option.map h.port, by
    rintro (_ | i) x
    · rfl
    · exact h.value i x.1⟩

theorem Word.weaken {w : α → Bits} (h : Word Γ w) (i : Inclusion Γ Δ e) :
    Word Δ (fun x => w (e x)) := h.pull e i.port i.value

theorem Num.weaken (h : Num Γ n) (i : Inclusion Γ Δ e) :
    Num Δ (fun x => n (e x)) := h.ones.weaken i

theorem Word.subst {w : α × ℕ → Bits} (h : Word Γ.bind w) (hn : Num Γ n) :
    Word Γ (fun x => w (x, n x)) := by
  have index := (hn.add (Num.const Γ 1)).ones
  apply index.letWord
  apply h.pull (fun x => (x, n x)) (fun i => i)
  rintro (_ | i) x <;> rfl

theorem Num.subst {m : α × ℕ → ℕ} (h : Num Γ.bind m) (hn : Num Γ n) :
    Num Γ (fun x => m (x, n x)) := h.ones.subst hn

theorem Word.subst₂ {w : (α × ℕ) × ℕ → Bits} {m : α → ℕ}
    (h : Word Γ.bind.bind w) (hm : Num Γ m) (hn : Num Γ n) :
    Word Γ (fun x => w ((x, m x), n x)) := (h.subst hn.lift).subst hm

theorem Num.subst₂ {u : (α × ℕ) × ℕ → ℕ} {m : α → ℕ}
    (h : Num Γ.bind.bind u) (hm : Num Γ m) (hn : Num Γ n) :
    Num Γ (fun x => u ((x, m x), n x)) := h.ones.subst₂ hm hn

theorem Word.under {w : α × ℕ → Bits} (h : Word Γ.bind w) :
    Word Γ.bind.bind (fun z => w (z.1.1, z.2)) := h.weaken (Inclusion.lift Γ).bind

theorem Num.under {m : α × ℕ → ℕ} (h : Num Γ.bind m) :
    Num Γ.bind.bind (fun z => m (z.1.1, z.2)) := h.ones.under

theorem Word.under₂ {w : (α × ℕ) × ℕ → Bits} (h : Word Γ.bind.bind w) :
    Word Γ.bind.bind.bind (fun z => w ((z.1.1.1, z.1.2), z.2)) :=
  h.weaken (Inclusion.lift Γ).bind.bind

theorem Num.under₂ {m : (α × ℕ) × ℕ → ℕ} (h : Num Γ.bind.bind m) :
    Num Γ.bind.bind.bind (fun z => m ((z.1.1.1, z.1.2), z.2)) := h.ones.under₂

end GI.RAM.Formula
