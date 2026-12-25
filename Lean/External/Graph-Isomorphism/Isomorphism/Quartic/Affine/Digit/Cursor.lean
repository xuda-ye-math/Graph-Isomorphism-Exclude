module

public import Isomorphism.Quartic.Affine.Digit.Witness

@[expose] public section

/-!
# Forward implementation of the restart recursion

A pending state carries the current problem and the product of
representatives on the right. A successful comparison appends its
factor on the left of that product. The two terminal forms are
absorbing, so a single loop bound suffices for every outcome.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Digit

open GI.Faithful GI.FiniteAlgebra.Dispatch
open GI.Vector.Affine.Frame.Restriction

variable {i : ℕ}

namespace Case

variable (z : Case i)

def replace (t : z.r.Problem z.v) (h : t.gens.length ≤ Fintype.card z.P ^ 2) : Case i :=
  { z with T := t, short := h }

def next (b : GeneratorCoset z.T.S) := z.replace (z.T.next b) (z.M.domain.reduce_bound _)

def live (q : z.M.G) := Driver.frame ((Codec.permutation z.m).put (z.u q)) ++ z.argument

open Classical in
def stop (q : z.M.G) :=
  if z.v = z.T.target then false :: Solvable.reply z.u (some ⟨z.T.gens,q⟩)
  else [false,false]

def resume (q : z.M.G) : Option (GeneratorCoset z.T.S) → Bits
  | none => [false,false]
  | some b => true :: (z.next b).live (b.rep.val * q)

def advance (E : GI.Vector.Affine.Short.Engine) (q : z.M.G) : Bits :=
  match z.T.inspect z.hs with
  | .fixed _ => z.stop q
  | .moved w => z.resume q (w.compare E).1

end Case

def Advances (i : ℕ) (E : GI.Vector.Affine.Short.Engine) :=
  ∀ {α : Type} (z : α → Case i) (q : ∀ a, (z a).M.G) (k : ℕ),
    GI.RAM.QuarticProjection.Inflation.Linear.Flow k (fun a => (z a).d) (fun a => (z a).cap)
      (fun a => (z a).live (q a)) (fun a => (z a).advance E (q a))

inductive Cursor (z : Case i)
  | active (t : z.r.Problem z.v) (sh : t.gens.length ≤ Fintype.card z.P ^ 2) (q : z.M.G)
  | found (l : List z.M.G) (sh : l.length ≤ Fintype.card z.P ^ 2) (q : z.M.G)
  | failed

namespace Cursor

variable {z : Case i} (E : GI.Vector.Affine.Short.Engine)

def initial (z : Case i) : Cursor z := .active z.T z.short 1

def wire : Cursor z → Bits
  | .active t sh q => true :: (z.replace t sh).live q
  | .found l _ q => false :: Solvable.reply z.u (some ⟨l,q⟩)
  | .failed => [false,false]

open Classical in
def finish (t : z.r.Problem z.v) (sh : t.gens.length ≤ Fintype.card z.P ^ 2) (q : z.M.G) :
    Cursor z :=
  if z.v = t.target then .found t.gens sh q else .failed

def resume (t : z.r.Problem z.v) (q : z.M.G) : Option (GeneratorCoset t.S) → Cursor z
  | none => .failed
  | some b => .active (t.next b) (z.M.domain.reduce_bound _) (b.rep.val * q)

def step : Cursor z → Cursor z
  | .active t sh q =>
    match t.inspect z.hs with
    | .fixed _ => finish t sh q
    | .moved w => resume t q (w.compare E).1
  | .found l sh q => .found l sh q
  | .failed => .failed

theorem active_step (t : z.r.Problem z.v) (sh : t.gens.length ≤ Fintype.card z.P ^ 2)
    (q : z.M.G) :
    wire (step E (.active t sh q : Cursor z)) = (z.replace t sh).advance E q := by
  rw [step]
  unfold Case.advance
  dsimp only [Case.replace]
  cases h : t.inspect z.hs with
  | fixed _ =>
    erw [h]
    simp only [finish,Case.stop]
    split <;> rfl
  | moved w =>
    erw [h]
    dsimp only
    have eq (s : Option (GeneratorCoset t.S)) :
        wire (resume t q s : Cursor z) = (z.replace t sh).resume q s := by
      cases s <;> rfl
    exact eq (w.compare E).1

theorem shift_twice {G : Type} [Group G] (q r : G) (x : Option (GeneratorCoset G)) :
    Result.shift (MonoidHom.id _) q (Result.shift (MonoidHom.id _) r x) =
      Result.shift (MonoidHom.id _) (r*q) x := by
  cases x <;> simp [Result.shift, mul_assoc]

theorem shift_one {G : Type} [Group G] (x : Option (GeneratorCoset G)) :
    Result.shift (MonoidHom.id _) 1 x = x := by
  cases x <;> simp [Result.shift]

theorem finish_fixed (t : z.r.Problem z.v) (sh : t.gens.length ≤ Fintype.card z.P ^ 2)
    (q : z.M.G) : step E (finish t sh q : Cursor z) = finish t sh q := by
  unfold finish
  split <;> rfl

theorem finish_wire (t : z.r.Problem z.v) (sh : t.gens.length ≤ Fintype.card z.P ^ 2)
    (q : z.M.G) (h : ∀ g ∈ t.S, z.M.action.act g z.v = z.v) :
    wire (finish t sh q : Cursor z) = false :: Solvable.reply z.u
      (Result.shift (MonoidHom.id _) q (t.done h).answer) := by
  by_cases he : z.v = t.target
  · simp [finish,he,Problem.done,Result.leaf,Result.shift,wire]
  · simp [finish,he,Problem.done,Result.leaf,Result.shift,wire]
    rfl

end Cursor

end GI.RAM.First.Quartic.Inflation.Affine.Digit
