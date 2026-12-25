module

public import GIReduce.Bound.LogSquared.Listed.Window

@[expose] public section

/-!
# Lifting the listed-layer reply through the actual pair group
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.Faithful.Window
open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport
variable {G H S : Type} [Group G] [Group H] [Group S] {q n s : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (E : Points f q ≃ Fin n)

variable (φ : S →* Perm s) (hi : Function.Injective φ)
    (a : GeneratorCoset (S × S)) (ha : a.solutions ⊆ matched p f)

def source : matched p f →* Perm (s+s) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (paired p f φ)

include hi in
theorem faithful : Function.Injective (source p f φ) :=
  finSumFinEquiv.permCongrHom.injective.comp (paired_injective p f φ hi)

variable [DecidableEq S]

def recover (r : (ask p f E a ha).Reply) :=
  (Filter.restore (CompareGraph.typed a ha) (encode p f E) (colour f E)
    (source p f φ) (faithful p f φ hi) r).map (GeneratorCoset.project (matched p f).subtype)

theorem exact_result {r : (ask p f E a ha).Reply} (hr : (ask p f E a ha).Valid r)
    (y : S × S) :
    y ∈ answers (recover p f E φ hi a ha r) ↔ y ∈ a.solutions ∧ p y.1 = p y.2 := by
  unfold recover
  change y ∈ (GeneratorCoset.interpret _).solutions ↔ _
  rw [projected_solutions]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hg,hm⟩ := (Filter.correct _ _ _ _ _ hr z).mp hz
    exact ⟨(CompareGraph.typed_iff a ha z).mp hg,(respects p f E a ha z).mp hm⟩
  rintro ⟨hy,he⟩
  let z : matched p f := ⟨y,ha hy⟩
  exact ⟨z,(Filter.correct _ _ _ _ _ hr z).mpr
    ⟨(CompareGraph.typed_iff a ha z).mpr hy,(respects p f E a ha z).mpr he⟩,rfl⟩

theorem short {r : (ask p f E a ha).Reply} {z}
    (hz : recover p f E φ hi a ha r = some z) :
    z.generators.length ≤ (s+s)^2 := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  exact Filter.length _ _ _ _ _ hu

end GI.LogSquared.Listed
