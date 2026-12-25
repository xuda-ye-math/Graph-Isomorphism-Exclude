module

public import Isomorphism.First.Quartic.First.Linear.Engine.Decision
public import Isomorphism.First.Quartic.First.Linear.Engine.Space
public import GIMachine.Graph.Rooted.Formula.Iterate

@[expose] public section

/-!
# Computing an indexed position from the input generators

Only a generator list is carried by the forward loop. Its bound is
independent of the index. A position beyond the end of the chain
returns the endpoint, including when the chain stopped early.
-/

namespace GI.Quartic.Large.Linear.Engine

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer
open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

variable {α : Type} {Γ : Context α} {x : α → Sample} {T : ∀ i, (x i).Slice}

def Sample.rounds (x : Sample) := x.j.degree^2+1

theorem Given.rounds (hx : Given Γ x phase) : Num Γ (fun i => (x i).rounds) :=
  (First.Cap.fixed_power hx.n 2).add (Num.const _ 1)

namespace Forward

variable (solve : Solver) (q : ∀ i, Cursor (x i).t ((x i).threshold phase) (T i))
  (hx : Given Γ x phase) (hb : At Γ x (fun i => (q i).here)) (ht : At Γ x T)
  (h : ∀ i, (q i).Built)

include solve hx hb ht h

theorem step : At Γ x (fun i => (q i).next.here) := by
  let p := fun i => Position.make (phase := phase) (x i) (T i) (q i) ⟨none,0⟩
  have hp : Position.Ready Γ p :=
    ⟨hx,hb,ht,Word.const Γ [false],h,fun _ _ eq => nomatch eq⟩
  exact (Position.choose hp solve).layer


omit hb in
theorem shifted (n : α → ℕ) (hu : At Γ x (fun i => ((q i).seek (n i)).here)) :
    At Γ x (fun i => ((q i).seek (n i+1)).here) := by
  have next := step (x := x) (T := T) solve (fun i => (q i).seek (n i)) hx hu ht
    (fun i => (h i).seek (n i))
  exact Word.congr next fun i => congrArg (x i).layer
    (congrArg Cursor.here ((q i).succ (n i)).symm)

omit hb in
theorem tick :
    let v := fun i m => (x i).layer ((q i).seek m).here
    Word ((Γ.reindex (@Prod.fst α ℕ)).adjoin (fun u => v u.1 u.2))
      (fun u => v u.1 (u.2+1)) := by
  intro v
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun u => v u.1 u.2)
  have here : Word Δ (fun u => v u.1 u.2) := Word.input Δ none
  have sample : Given Δ (fun u => x u.1) phase := hx.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
  have target : At Δ (fun u => x u.1) (fun u => T u.1) :=
    Word.pull (Δ := Δ) ht Prod.fst some (fun _ _ => rfl)
  exact shifted (α := α × ℕ) (Γ := Δ) (x := fun u => x u.1) (T := fun u => T u.1) solve
    (fun u => q u.1) sample target (fun u => h u.1) Prod.snd here

theorem seek {n : α → ℕ} (hn : Num Γ n) :
    At Γ x (fun i => ((q i).seek (n i)).here) := by
  let v := fun i m => (x i).layer ((q i).seek m).here
  have start : Word Γ (fun i => v i 0) :=
    Word.congr hb fun i => congrArg (x i).layer (congrArg Cursor.here (q i).zero.symm)
  exact Word.iterate (v := v) start hn (tick solve q hx ht h) hx.listBound
    (fun i m _ => (x i).layer_limit ((q i).seek m).here)

theorem endpoint : At Γ x (fun i => (q i).plan.last) :=
  Word.congr (seek solve q hx hb ht h hx.rounds) fun i => congrArg (x i).layer
    ((q i).finish (x i).rounds (q i).plan.levels_bound ⟨none,0⟩).1

end Forward
end GI.Quartic.Large.Linear.Engine
