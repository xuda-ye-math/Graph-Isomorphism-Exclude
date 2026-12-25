module

public import Isomorphism.First.Quartic.First.Linear.Engine.Forward
public import Isomorphism.First.Quartic.First.Linear.Engine.Return
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Computing the return from a profile

The reverse loop stores a bounded pair answer. At its n-th step it
recomputes the forward position indexed by the remaining loop count.
The cost of that entire prefix occurs inside the loop body.
-/

namespace GI.Quartic.Large.Linear.Engine.Reverse

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Layer
open GI.RAM.First.Quartic.Inflation.Solvable (Solver)

variable {α : Type} {Γ : Context α} {x : α → Sample} {T : ∀ i, (x i).Slice}
  (solve : Solver) (q : ∀ i, Cursor (x i).t ((x i).threshold phase) (T i))
  (hx : Given Γ x phase) (hb : At Γ x (fun i => (q i).here)) (ht : At Γ x T)
  (h : ∀ i, (q i).Built)
  (z : ∀ i, (x i).t.Profile (x i).t.affineRate (q i).plan.last)

include solve hx hb ht h

theorem step {n : α → ℕ} (hn : Num Γ n) (hi : ∀ i, n i < (x i).rounds)
    (hr : AtPairs Γ x (fun i => (q i).returning (z i) (x i).rounds (n i))) :
    AtPairs Γ x (fun i => (q i).returning (z i) (x i).rounds (n i+1)) := by
  let k := fun i => (x i).rounds - (n i+1)
  have hk : Num Γ k := hx.rounds.sub (hn.add (Num.const _ 1))
  let p := fun i => Position.make (phase := phase) (x i) (T i) ((q i).seek (k i))
    ((q i).returning (z i) (x i).rounds (n i))
  have hp : Position.Ready Γ p := ⟨hx,Forward.seek solve q hx hb ht h hk,ht,hr,
    fun i => (h i).seek (k i),fun i _ ha => (q i).returning_agrees (z i) (hi i) ha⟩
  exact Word.congr (Position.choose hp solve).reply fun i =>
    congrArg (x i).pairs ((q i).returning_step (z i) (hi i))

theorem tick :
    let N := fun i => (x i).rounds
    let v := fun i n => (x i).pairs ((q i).returning (z i) (N i) n)
    Word ((Γ.bindFin N).adjoin (fun u => v u.1 u.2.val))
      (fun u => v u.1 (u.2.val+1)) := by
  intro N v
  let Δ := (Γ.bindFin N).adjoin (fun u => v u.1 u.2.val)
  have old : Word Δ (fun u => v u.1 u.2.val) := Word.input Δ none
  have idx : Num Δ (fun u => u.2.val) :=
    (Num.finIndex Γ N).pull id some (fun _ _ => rfl)
  have sample : Given Δ (fun u => x u.1) phase :=
    hx.pull (Δ := Δ) Sigma.fst (fun k => some (some k)) (fun _ _ => rfl)
  have base : At Δ (fun u => x u.1) (fun u => (q u.1).here) :=
    Word.pull (Δ := Δ) hb Sigma.fst (fun k => some (some k)) (fun _ _ => rfl)
  have target : At Δ (fun u => x u.1) (fun u => T u.1) :=
    Word.pull (Δ := Δ) ht Sigma.fst (fun k => some (some k)) (fun _ _ => rfl)
  exact step (α := Σ i, Fin (N i)) (Γ := Δ) (x := fun u => x u.1) (T := fun u => T u.1) solve
    (fun u => q u.1) sample base target (fun u => h u.1) (fun u => z u.1)
    idx (fun u => u.2.isLt) old

theorem carry (hz : AtPairs Γ x (fun i => (z i).result.data))
    (hs : ∀ i, (x i).short (z i).result.data) :
    AtPairs Γ x (fun i => (x i).t.carry (q i).plan (z i).result.data) := by
  let v := fun i n => (x i).pairs ((q i).returning (z i) (x i).rounds n)
  have start : Word Γ (fun i => v i 0) := Word.congr hz fun i => congrArg (x i).pairs
    ((q i).returning_start (z i) (N := (x i).rounds) (q i).plan.levels_bound).symm
  have bound (i n) : (v i n).length ≤ (x i).pairLimit :=
    (x i).pair_limit _ ((q i).returning_short (z i) (x i).rounds n (hs i))
  have loop := Word.iterateFin (v := v) start hx.rounds (tick solve q hx hb ht h z)
    hx.pairLimit (fun i n _ => bound i n)
  exact Word.congr loop fun i => congrArg (x i).pairs
    ((q i).returning_end (z i) (x i).rounds)

end GI.Quartic.Large.Linear.Engine.Reverse
