module

public import GIMachine.Quartic.Solvable.Stack.Result

@[expose] public section

/-!
# A relational presentation of the two-call interpreter

The semantic trace chooses the two children at a branch. Only the
downward command and the input after the first return must be readable
by the machine. In particular, neither child rank is a field on the wire.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First.Quartic.Inflation.Solvable.Stack

structure Rules where
  down : Bits → Bits → Prop
  up : Bits → Bits → Bits → Prop

structure Implements (D : Rules) : Prop where
  down : ∀ {α : Type} {Γ : Context α} {x y : α → Bits},
    (∀ i, D.down (x i) (y i)) → Word Γ x → Word Γ y
  up : ∀ {α : Type} {Γ : Context α} {x y z : α → Bits},
    (∀ i, D.up (x i) (y i) (z i)) → Word Γ x → Word Γ y → Word Γ z

inductive Tree (D : Rules) (room : ℕ) : Bits → Bits → ℕ → Type 1 where
  | done {x y n} (step : D.down x (false::y)) (hx : x.length ≤ room)
      (hy : y.length ≤ room) (hn : 1 ≤ n) : Tree D room x y n
  | branch {x a b c y n i j} (step : D.down x (true::a)) (ret : D.up x b c)
      (left : Tree D room a b i) (right : Tree D room c y j)
      (hx : x.length ≤ room) (hn : i+j+2 ≤ n) : Tree D room x y n

variable {D : Rules} {room i j n : ℕ} {x y a b c : Bits}

abbrev Trace (D : Rules) (room : ℕ) (x y : Bits) (n : ℕ) :=
  Nonempty (Tree D room x y n)

theorem Trace.done (step : D.down x (false::y)) (hx : x.length ≤ room)
    (hy : y.length ≤ room) (hn : 1 ≤ n) : Trace D room x y n :=
  ⟨.done step hx hy hn⟩

theorem Trace.branch (step : D.down x (true::a)) (ret : D.up x b c)
    (left : Trace D room a b i) (right : Trace D room c y j)
    (hx : x.length ≤ room) (hn : i+j+2 ≤ n) : Trace D room x y n :=
  ⟨.branch step ret left.some right.some hx hn⟩

structure Node (D : Rules) where
  input : Bits
  output : Bits
  rank : ℕ
  space : ℕ
  cert : Tree D space input output rank

namespace Node

def split (p : Node D) : Option (Node D × Node D) :=
  match p.cert with
  | .done .. => none
  | .branch _ _ l r _ _ => some (⟨_,_,_,_,l⟩,⟨_,_,_,_,r⟩)

theorem out (t : Tree D room x y n) : y.length ≤ room := by
  induction t with
  | done _ _ hy _ => exact hy
  | branch _ _ _ _ _ _ _ ih => exact ih

theorem cut (p q r : Node D) (h : p.split = some (q,r)) :
    q.rank+r.rank+2 ≤ p.rank ∧ (q.space ≤ p.space ∧ r.space ≤ p.space) ∧
      r.output = p.output ∧ D.up p.input q.output r.input := by
  rcases p with ⟨x,y,n,m,t⟩
  cases t with
  | done => cases h
  | branch _ ret _ _ _ hn =>
    simp only [split,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨hn,⟨le_rfl,le_rfl⟩,rfl,ret⟩

def spec (D : Rules) : Spec (Node D) where
  input := input
  output := output
  rank := rank
  room := space
  call := split
  positive := by
    rintro ⟨x,y,n,m,t⟩
    cases t with
    | done _ _ _ hn => exact hn
    | branch _ _ _ _ _ hn => exact (by omega : 1 ≤ n)
  smallIn := by
    rintro ⟨x,y,n,m,t⟩
    cases t with
    | done _ hx => exact hx
    | branch _ _ _ _ hx => exact hx
  smallOut p := out p.cert
  decrease p q r h := (cut p q r h).1
  space p q r h := (cut p q r h).2.1
  answer p q r h := (cut p q r h).2.2.1

theorem command (p : Node D) : D.down p.input ((spec D).command p) := by
  rcases p with ⟨x,y,n,m,t⟩
  cases t with
  | done h => exact h
  | branch h => exact h

theorem runs (f : Implements D) : Runs (spec D) where
  down p h := f.down (fun a => command (p a)) h
  up p q r h hp hq := f.up (fun a => (cut (p a) (q a) (r a) (h a)).2.2.2) hp hq

end Node

theorem Implements.compute {α : Type} {Γ : Context α}
    {x y : α → Bits} {r m n : α → ℕ} (f : Implements D)
    (t : ∀ a, Trace D (m a) (x a) (y a) (r a))
    (hx : Word Γ x) (hm : Num Γ m) (hn : Num Γ n) (hr : ∀ a, r a ≤ n a) :
    Word Γ y :=
  (Node.runs f).compute_le (fun a => ⟨_,_,_,_,(t a).some⟩) hx hn hm hr (fun _ => le_rfl)

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
