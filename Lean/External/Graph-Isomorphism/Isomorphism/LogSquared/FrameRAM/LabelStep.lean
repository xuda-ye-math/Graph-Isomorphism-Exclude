module

public import Isomorphism.LogSquared.FrameRAM.RegularTests
public import Isomorphism.First.Quartic.Projection.Cyclic.Single
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs
public import GIReduce.Position.Batches.Regular

@[expose] public section

/-! # Impose equality at one named factor of a correlated coset -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

variable {S T : Type} [Group S] [Group T] [Fintype T] [DecidableEq T]
    (f : S →* T)

abbrev test := (regular T).comap f

omit [Fintype T] [DecidableEq T] in
theorem anchor (g : S) : (test f).act 1 g = f g := one_mul _

def meet (p : GeneratorCoset (S × S)) :=
  Equalizer.single (test f) 1 p

theorem exact_meet (p : GeneratorCoset (S × S)) :
    answers (meet f p) = p.solutions ∩ (equalPairs f f : Set (S × S)) := by
  have h : (⋃ q ∈ Equalizer.successes (test f) 1 p, q.solutions) =
      p.solutions ∩ (equalPairs f f : Set (S × S)) := by
    ext g
    rw [Set.mem_iUnion₂]
    simp only [exists_prop,Equalizer.success_iff,Set.mem_inter_iff,SetLike.mem_coe,
      mem_equalPairs,Equalizer.sameImage,anchor]
  have closed : TernaryClosed (equalPairs f f : Set (S × S)) := by
    intro _ _ _ hg hh hx
    exact (equalPairs f f).mul_mem
      ((equalPairs f f).mul_mem hg ((equalPairs f f).inv_mem hh)) hx
  exact (GeneratorCoset.mergeSuccesses_correct _
    (h.symm ▸ (rightSet_ternary _ _).inter closed)).trans h

def step (z : Option (GeneratorCoset (S × S))) :=
  BudgetTest.shorten groupMember (z.bind (meet f))

theorem exact_step (z : Option (GeneratorCoset (S × S))) :
    answers (step f z) = answers z ∩ (equalPairs f f : Set (S × S)) := by
  rw [step,BudgetTest.shorten_exact _ groupMember_spec]
  cases z with
  | none => exact (Set.empty_inter _).symm
  | some p => exact exact_meet f p

theorem step_length {n : ℕ} (u : S →* Perm n) (hu : Function.Injective u)
    (z : Option (GeneratorCoset (S × S))) {p : GeneratorCoset (S × S)}
    (hp : step f z = some p) : p.generators.length ≤ (n+n)^2 := by
  let _ := Finite.of_injective _ hu
  obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hp
  simpa only [Nat.card_fin,pow_two] using compressWith_length (Wreath.square u)
    (Wreath.square_injective u hu) groupMember_spec x.generators

end GI.LogSquared.FrameRAM.ListedPair
end
