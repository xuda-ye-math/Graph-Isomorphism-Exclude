module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Numbered tables with an explicit work allowance

The direct and split adapters preserve the original ordered requests.
Both routes receive the same function of the degree. The cost of the table itself
is still its original bound in terms of the smaller request scale.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary.Table.Local GI.Quartic.OrdinaryRAM.TableLocal

structure EnumerationComputes {r : Rates} (T : ∀ d, 5 ≤ d → Reduction r d)
    (work : ℕ → ℕ := GI.Enumeration.workScale) : Prop where
  priced : ∀ d hd, (T d hd).Priced
  execute : ∀ {α : Type} {Γ : Context α} (x : α → Session)
    (U : ∀ i, Reduction (x i).r (x i).d) (hd : ∀ i, 5 ≤ (x i).d),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (T (x i).d (hd i))) →
    Num Γ (fun i => (x i).d) → Num Γ (fun i => work (x i).d) →
    Word Γ (fun i => (x i).input) →
    (∀ i, (x i).valid ((U i).expand (x i).R (x i).t)) →
    Handles Γ x (fun i => (x i).used ((U i).expand (x i).R (x i).t)) →
    Executes Γ x (fun i => (U i).expand (x i).R (x i).t)

namespace EnumerationComputes

variable {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}
    {work : ℕ → ℕ} (run : EnumerationComputes T work)

include run

theorem bound (x : Call) (hd : 5 ≤ x.d) (rate : x.r = r)
    (actual : HEq x.T (T x.d hd)) : x.T.Priced := by
  subst r
  rw [eq_of_heq actual]
  exact run.priced x.d hd

variable {α : Type} {Γ : Context α} (x : α → Call) (hd : ∀ i, 5 ≤ (x i).d)
    (rate : ∀ i, (x i).r = r) (actual : ∀ i, HEq (x i).T (T (x i).d (hd i)))
    (degree : Num Γ (fun i => (x i).d)) (scale : Num Γ (fun i => work (x i).d))
    (input : Word Γ (fun i => (x i).session.input)) (valid : ∀ i, (x i).valid)

include hd rate actual degree scale input valid

theorem inner (ports : Handles Γ (fun i => (x i).session)
    (fun i => (x i).session.used (x i).inner)) :
    Executes Γ (fun i => (x i).session) (fun i => (x i).inner) :=
  run.execute (fun i => (x i).session) (fun i => (x i).T) hd rate actual degree scale input
    (fun i => (x i).good (run.bound _ _ (rate i) (actual i)) (valid i)) ports

variable (header : Word Γ (fun i => (x i).header))

include header

theorem direct (mode : ∀ i, (x i).mode = .direct) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  adapted (x := x) (run.inner x hd rate actual degree scale input valid
    (TableRAM.direct (x := x) (fun i => run.bound _ _ (rate i) (actual i)) mode valid header))

theorem split (S : ∀ i, Split (x i).R) (mode : ∀ i, (x i).mode = .split (S i))
    (data : Given Γ (fun i => (x i).R) S) :
    Plays Γ (fun i => (x i).log) (fun i => (x i).answer) :=
  adapted (x := x) (run.inner x hd rate actual degree scale input valid
    (TableRAM.split (x := x) S data (fun i => run.bound _ _ (rate i) (actual i)) mode valid header))

end EnumerationComputes

end GI.Quartic.TableRAM
