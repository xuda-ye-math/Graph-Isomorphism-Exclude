module

public import GIReduce.Abelian.Preliminary.Split.Trace
public import GIReduce.Abelian.Preliminary.Cheap

@[expose] public section

/-!
# Exact intersection after the split dialogue

Only the right coset must be full over the invisible kernel. The
left coset is arbitrary. Keeping the first projection after equality
therefore gives the exact intersection on the original cover.
-/

namespace GI.Abelian.Preliminary.GeneralCenters

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} [Group H] {G W : Type*} [Group G] [Group W]
    (q : H →* G) (z : H →* W) (Z : Subgroup G)
    (S T : GeneratorCoset H) (full : q.ker ≤ listGroup T.generators)

include full

theorem first_projection :
    Prod.fst '' (pairedSet z S.solutions T.solutions ∩ (equalPairs q q : Set (H × H))) =
      S.solutions ∩ T.solutions := by
  have hT : q ⁻¹' (q '' T.solutions) = T.solutions := (Request.full_iff ⟨[],T⟩ q).mpr full
  ext x
  constructor
  · rintro ⟨p,⟨hp,he⟩,rfl⟩
    refine ⟨hp.1,?_⟩
    rw [← hT]
    exact ⟨p.2,hp.2.1,((mem_equalPairs _ _ _).mp he).symm⟩
  intro h
  exact ⟨(x,x),⟨⟨h.1,h.2,rfl⟩,rfl⟩,rfl⟩

variable (s : ∀ x : Stage H H (H × H), x.Reply) (hz : Resolves q z Z)

include hz in
theorem last (p : Option (GeneratorCoset (H × H)))
    (hp : answers p = pairedSet z S.solutions T.solutions)
    (hr : ∀ x ∈ (close p).requests s, Stage.Good q Z x (s x)) :
    answers ((close p).run s) = S.solutions ∩ T.solutions := by
  rw [← first_projection q z S T full,← hp]
  cases p with
  | none =>
    change (∅ : Set H) = Prod.fst '' ((∅ : Set (H × H)) ∩ _)
    simp
  | some p =>
    let t : Option (GeneratorCoset (H × H)) := s (.centers p)
    have hx := hr (.centers p) List.mem_cons_self
      (aligned_pair q z Z hz S.solutions T.solutions p hp)
    change answers t = _ at hx
    change answers (exit t) = _
    rw [exit_exact,hx]
    rfl

variable {P U Q : Type*} [Group P] [Group U] [Group Q]
    (f : H →* P) (g : H →* U) (N L A : List H) {n : ℕ}
    (u : H →* Perm n) (hu : Function.Injective u)
    (hL : listGroup L = g.ker) (hA : listGroup A = ⊤) (hs : Aggregate.Separates f g z)

include hz hL hA hs

theorem middle (p : Option (GeneratorCoset (H × H)))
    (hp : answers p = pairedSet f S.solutions T.solutions)
    (hr : ∀ x ∈ (Split.next L A u hu p).requests s, Stage.Good q Z x (s x)) :
    answers ((Split.next L A u hu p).run s) = S.solutions ∩ T.solutions := by
  cases p with
  | none =>
    have he := Aggregate.failed f g z hs _ _ hp.symm
    rw [← first_projection q z S T full,he]
    change (∅ : Set H) = _
    simp
  | some p =>
    let o : Stage H H (H × H) := .ordinary (Split.diagonal L A p)
    let a : Option (GeneratorCoset (H × H)) := s o
    have ha : (Split.diagonal L A p).Correct a := hr _ List.mem_cons_self
    exact last q z Z S T full s hz _
      (Split.recover_exact L A p u hu f g z _ _ hs hL hA hp a ha)
      (fun x hx => hr x (List.mem_cons_of_mem _ hx))

theorem correct [DecidableEq Q] (θ : H →* Q)
    (hN : listGroup N = f.ker) (hθ : ∀ x y, f x = f y → θ x = θ y)
    (hr : ∀ x ∈ (Split.dialogue θ N L A u hu S T).requests s,
      Stage.Good q Z x (s x)) :
    answers ((Split.dialogue θ N L A u hu S T).run s) = S.solutions ∩ T.solutions := by
  let a : Option (GeneratorCoset H) := s (.matching (Cover.question N S T))
  have ha : (Cover.question N S T).Correct a := hr _ List.mem_cons_self
  exact middle q z Z S T full s hz f g L A u hu hL hA hs _
    (Split.matched_exact θ N u hu S T f hN hθ a ha)
    (fun x hx => hr x (List.mem_cons_of_mem _ hx))

end GI.Abelian.Preliminary.GeneralCenters
