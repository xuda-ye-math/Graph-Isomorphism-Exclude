module

public import GIReduce.Bound.Layers.Compare
public import GIReduce.Bound.LogSquared.Cyclic.Filter

@[expose] public section

/-!
# One binary comparison for a listed layer

Every coordinate carries one copy of the kernel. The string marks
its identity. The cost of testing the marks must not contain a
factor exponential in the number of coordinates.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.Faithful.Window
open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport
variable {G H S : Type} [Group G] [Group H] [Group S] {q n s : ℕ}
    (p : S →* Wreath G (Fin q)) (f : G →* H)
    (E : Points f q ≃ Fin n)

theorem marks_exact (z : matched p f) :
    (∀ x : Points f q, ((action p f).act x z).2 = 1 ↔ x.2 = 1) ↔
      p z.val.1 = p z.val.2 := by
  have he (i : Fin q) (y : f.ker) :
      ((action p f).act (i,y) z).2 = 1 ↔ y = (motion p f z).base i 1 :=
    Equiv.Perm.inv_eq_iff_eq
  constructor
  · intro h
    refine Wreath.ext (funext fun i => ?_) (outer p f z)
    exact (AffinePair.fixes_one _ (difference p f z i)).mp
      ((he i 1).mp ((h (i,1)).mpr rfl)).symm
  intro h x
  have hi : (motion p f z).base x.1 1 = 1 :=
    (AffinePair.fixes_one _ (difference p f z x.1)).mpr (congrFun (congrArg Wreath.base h) x.1)
  exact (he x.1 x.2).trans (by rw [hi])

def encode : matched p f →* Perm n :=
  E.permCongrHom.toMonoidHom.comp (action p f).toPerm

def colour (i : Fin n) : Bool := decide (i = E ((E.symm i).1,1))

theorem colour_iff (x : Points f q) : colour f E (E x) = true ↔ x.2 = 1 := by
  cases x
  simp [colour]

theorem encode_inv (z : matched p f) (x : Points f q) :
    (encode p f E z)⁻¹ (E x) = E ((action p f).act x z) := by
  rw [← map_inv]
  change E.permCongr ((action p f).toPerm z⁻¹) (E x) = _
  simp [Equiv.permCongr_apply]

variable (a : GeneratorCoset (S × S)) (ha : a.solutions ⊆ matched p f)

abbrev ask := Filter.task (CompareGraph.typed a ha) (encode p f E) (colour f E)

theorem respects (z : matched p f) :
    (ask p f E a ha).Matches (encode p f E z) ↔ p z.val.1 = p z.val.2 := by
  rw [← Task.matches_inv,← marks_exact]
  constructor
  · intro h x
    have hx := h (E x)
    change colour f E (E x) = colour f E _ at hx
    rw [encode_inv] at hx
    rw [← colour_iff f E,← colour_iff f E x,hx]
  intro h i
  obtain ⟨x,rfl⟩ := E.surjective i
  change colour f E (E x) = colour f E _
  rw [encode_inv,Bool.eq_iff_iff,colour_iff,colour_iff]
  exact (h x).symm

end GI.LogSquared.Listed
