module

public import GIReduce.Abelian.Preliminary.Split.Live
public import GIReduce.Abelian.Preliminary.Controller.Spec

@[expose] public section

/-!
# The exceptional split controller on one chart

The matched pairs are tested for live common-top data before the
ordinary question. The trace therefore has the same shape and the
same denominator lists even for arbitrary replies.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} {Q : Type*} [Group H] [Group Q] [DecidableEq Q]
    (θ : H →* Q) (N L A : List H) {n : ℕ} (u : H →* Perm n) (hu : Function.Injective u)
    (S T : GeneratorCoset H)

def matched (a : Option (GeneratorCoset H)) :=
  (Cover.pairs N S T u hu a).filter (live θ)

def next (p : Option (GeneratorCoset (H × H))) :
    Query (@Stage.Reply H H (H × H)) (Option (GeneratorCoset H)) :=
  match p with
  | none => .done none
  | some b => .ask (.ordinary (diagonal L A b)) fun a => close (recover L b u hu a)

def dialogue : Query (@Stage.Reply H H (H × H)) (Option (GeneratorCoset H)) :=
  .ask (.matching (Cover.question N S T)) fun a => next L A u hu (matched θ N u hu S T a)

variable (service : ∀ x : Stage H H (H × H), x.Reply)

theorem schedule :
    Stage.Schedule ((dialogue θ N L A u hu S T).requests service) ∧
      (dialogue θ N L A u hu S T).localCost service = 0 := by
  let k : Stage H H (H × H) := .matching (Cover.question N S T)
  let a : Option (GeneratorCoset H) := service k
  change Stage.Schedule (k :: (next L A u hu (matched θ N u hu S T a)).requests service) ∧
    (next L A u hu (matched θ N u hu S T a)).localCost service = 0
  generalize matched θ N u hu S T a = t
  cases t with
  | none => exact ⟨.stop _,rfl⟩
  | some b =>
    let o : Stage H H (H × H) := .ordinary (diagonal L A b)
    let c : Option (GeneratorCoset (H × H)) := service o
    change Stage.Schedule (k :: o :: (close (recover L b u hu c)).requests service) ∧
      (close (recover L b u hu c)).localCost service = 0
    generalize recover L b u hu c = p
    cases p with
    | none => exact ⟨.pair _ _,rfl⟩
    | some p => exact ⟨.full _ _ p,rfl⟩

variable {P U W : Type*} [Group P] [Group U] [Group W]
    (f : H →* P) (g : H →* U) (z : H →* W)
    (hN : listGroup N = f.ker) (hθ : ∀ x y, f x = f y → θ x = θ y)

include hN hθ in
theorem matched_exact (a : Option (GeneratorCoset H)) (ha : (Cover.question N S T).Correct a) :
    answers (matched θ N u hu S T a) = pairedSet f S.solutions T.solutions := by
  have hp := Cover.pairs_exact f N S T u hu hN a ha
  rw [matched]
  generalize Cover.pairs N S T u hu a = p at hp ⊢
  cases p with
  | none => exact hp
  | some p =>
    have hl : live θ p = true := (live_iff _ _).mpr (by
      change p.solutions = _ at hp
      rw [hp]
      exact fun x hx => hθ _ _ hx.2.2)
    rw [Option.filter,ite_eq_left hl]
    exact hp

variable {G : Type*} [Group G] (q : H →* G) (Z : Subgroup G)
    (hL : listGroup L = g.ker) (hA : listGroup A = ⊤)
    (hz : Resolves q z Z) (hs : Aggregate.Separates f g z)

include hL hA hz hs

omit [DecidableEq Q] in
theorem next_exact (p : Option (GeneratorCoset (H × H)))
    (hp : answers p = pairedSet f S.solutions T.solutions)
    (hr : ∀ x ∈ (next L A u hu p).requests service, Stage.Good q Z x (service x)) :
    q '' answers ((next L A u hu p).run service) = q '' S.solutions ∩ q '' T.solutions := by
  cases p with
  | none =>
    rw [paired_empty q z Z hz _ _ (Aggregate.failed f g z hs _ _ hp.symm)]
    exact Set.image_empty _
  | some p =>
    let o : Stage H H (H × H) := .ordinary (diagonal L A p)
    let a : Option (GeneratorCoset (H × H)) := service o
    have ha : (diagonal L A p).Correct a := hr _ List.mem_cons_self
    exact close_exact q z Z service hz _ _ _
      (recover_exact L A p u hu f g z _ _ hs hL hA hp a ha)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

include hN hθ in
theorem correct (hr : ∀ x ∈ (dialogue θ N L A u hu S T).requests service,
    Stage.Good q Z x (service x)) :
    q '' answers ((dialogue θ N L A u hu S T).run service) =
      q '' S.solutions ∩ q '' T.solutions := by
  let a : Option (GeneratorCoset H) := service (.matching (Cover.question N S T))
  have ha : (Cover.question N S T).Correct a := hr _ List.mem_cons_self
  exact next_exact L A u hu S T service f g z q Z hL hA hz hs _
    (matched_exact θ N u hu S T f hN hθ a ha) (fun x hx => hr x (List.mem_cons_of_mem _ hx))

end GI.Abelian.Preliminary.Split
