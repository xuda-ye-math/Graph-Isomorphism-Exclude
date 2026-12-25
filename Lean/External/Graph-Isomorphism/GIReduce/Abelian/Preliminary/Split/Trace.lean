module

public import GIReduce.Abelian.Preliminary.Split.Script

@[expose] public section

/-!
# Data bounds on every split transcript

A wrong matching reply cannot dispatch an ordinary input outside
the common-top subgroup. Lengths are bounded in terms of the returned
lists even before the services are proved correct.
-/

namespace GI.Abelian.Preliminary.Split

open GI.Faithful GI.FiniteAlgebra.Transport

variable {H : Type} {Q : Type*} [Group H] [Group Q] [DecidableEq Q]
    (θ : H →* Q) (N L A : List H) {n : ℕ} (u : H →* Perm n) (hu : Function.Injective u)
    (S T : GeneratorCoset H) (s : ∀ x : Stage H H (H × H), x.Reply)

theorem ordinary_visited (t : Test (H × H))
    (ht : .ordinary t ∈ (dialogue θ N L A u hu S T).requests s) :
    ∃ b : GeneratorCoset (H × H), live θ b = true ∧ t = diagonal L A b ∧
      ∃ a : GeneratorCoset H, s (.matching (Cover.question N S T)) = some a ∧
        b.generators.length ≤ a.generators.length +
          Cover.overhead n T.generators N + Cover.overhead n S.generators N := by
  let k : Stage H H (H × H) := .matching (Cover.question N S T)
  let y : Option (GeneratorCoset H) := s k
  change .ordinary t ∈ k :: (next L A u hu (matched θ N u hu S T y)).requests s at ht
  have hm := (List.mem_cons.mp ht).resolve_left (by simp [k])
  cases he : matched θ N u hu S T y with
  | none => simp [he,next,Query.requests] at hm
  | some b =>
    obtain ⟨hb,hl⟩ := Option.filter_eq_some_iff.mp he
    refine ⟨b,hl,?_,Cover.pairs_length N S T u hu y b hb⟩
    rw [he] at hm
    let o : Stage H H (H × H) := .ordinary (diagonal L A b)
    let c : Option (GeneratorCoset (H × H)) := s o
    change .ordinary t ∈ o :: (close (recover L b u hu c)).requests s at hm
    cases h : recover L b u hu c <;> simpa [h,o,close,Query.requests] using hm

theorem ordinary_live (hl : listGroup L ≤ θ.ker) (ha : listGroup A = ⊤)
    (t : Test (H × H)) (ht : .ordinary t ∈ (dialogue θ N L A u hu S T).requests s) :
    t.left.solutions ⊆ (equalPairs θ θ : Set (H × H)) ∧
    t.right.solutions ⊆ (equalPairs θ θ : Set (H × H)) := by
  obtain ⟨b,hb,rfl,_⟩ := ordinary_visited θ N L A u hu S T s t ht
  exact diagonal_live θ b hl ha hb

omit [DecidableEq Q] in
theorem diagonal_length (b : GeneratorCoset (H × H)) :
    (diagonal L A b).left.generators.length = A.length + (L.length + L.length) ∧
    (diagonal L A b).right.generators.length = b.generators.length + (L.length + L.length) := by
  simp [diagonal,Cover.question,Cover.saturate,Paired.diagonalCoset,productGenerators]

end GI.Abelian.Preliminary.Split
