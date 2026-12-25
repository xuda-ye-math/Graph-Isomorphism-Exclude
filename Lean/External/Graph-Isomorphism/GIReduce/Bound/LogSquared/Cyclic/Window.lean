module

public import GIReduce.Bound.LogSquared.Cyclic.Action
public import GIReduce.Bound.LogSquared.Cyclic.Filter

@[expose] public section

/-!
# A numbered affine question and its full inverse image

An arbitrary numbering is allowed. The shift is inverted at the
string boundary. The source representation is used only for lifts.
-/

namespace GI.LogSquared.Cyclic
open GI.Faithful GI.Faithful.Window
open GI.Position GI.Position.Equalizer GI.FiniteAlgebra.Transport

variable {d n : ℕ} (t : TopQuestion d) (m p : ℕ) (E : Space t m p ≃ Fin n)

def encode : aligned t m →* Perm n :=
  E.permCongrHom.toMonoidHom.comp (action t m p).toPerm

def colour (i : Fin n) : Bool :=
  decide (i = E ((E.symm i).1,1))

theorem colour_iff (x : Space t m p) : colour t m p E (E x) = true ↔ marked t m p x := by
  cases x; simp [colour,marked]

theorem encode_inv (z : aligned t m) (x : Space t m p) :
    (encode t m p E z)⁻¹ (E x) = E ((action t m p).act x z) := by
  rw [← map_inv]
  change E.permCongr ((action t m p).toPerm z⁻¹) (E x) = _
  simp [Equiv.permCongr_apply]

variable (a : GeneratorCoset (t.Source × t.Source)) (ha : a.solutions ⊆ aligned t m)

abbrev ask := Filter.task (CompareGraph.typed a ha) (encode t m p E) (colour t m p E)

theorem respects (z : aligned t m) :
    (ask t m p E a ha).Matches (encode t m p E z) ↔
    t.powerTarget (m*p) z.val.1 = t.powerTarget (m*p) z.val.2 := by
  rw [← Task.matches_inv,← preserves]
  constructor
  · intro h x
    have hx := h (E x)
    change colour t m p E (E x) = colour t m p E _ at hx
    rw [encode_inv] at hx
    rw [← colour_iff t m p E,← colour_iff t m p E x,hx]
  · intro h i
    obtain ⟨x,rfl⟩ := E.surjective i
    change colour t m p E (E x) = colour t m p E _
    rw [encode_inv,Bool.eq_iff_iff,colour_iff,colour_iff]
    exact (h x).symm

def source : aligned t m →* Perm (t.points+t.points) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (((Equiv.Perm.sumCongrHom _ _).comp (t.faithful.prodMap t.faithful)).comp
      (aligned t m).subtype)

theorem faithful : Function.Injective (source t m) :=
  finSumFinEquiv.permCongrHom.injective.comp (Equiv.Perm.sumCongrHom_injective.comp
    ((t.faithful_injective.prodMap t.faithful_injective).comp (aligned t m).subtype_injective))

local instance : DecidableEq (aligned t m) := (faithful t m).decidableEq

def restore (r : (ask t m p E a ha).Reply) :=
  (Filter.restore (CompareGraph.typed a ha) (encode t m p E) (colour t m p E)
    (source t m) (faithful t m) r).map (GeneratorCoset.project (aligned t m).subtype)

theorem exact_result {r : (ask t m p E a ha).Reply} (hr : (ask t m p E a ha).Valid r)
    (y : t.Source × t.Source) :
    y ∈ answers (restore t m p E a ha r) ↔
      y ∈ a.solutions ∧ t.powerTarget (m*p) y.1 = t.powerTarget (m*p) y.2 := by
  unfold restore
  change y ∈ (GeneratorCoset.interpret _).solutions ↔ _
  rw [projected_solutions]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hg,hm⟩ := (Filter.correct _ _ _ _ _ hr z).mp hz
    exact ⟨(CompareGraph.typed_iff a ha z).mp hg,(respects t m p E a ha z).mp hm⟩
  · rintro ⟨hy,he⟩
    let z : aligned t m := ⟨y,ha hy⟩
    exact ⟨z,(Filter.correct _ _ _ _ _ hr z).mpr
      ⟨(CompareGraph.typed_iff a ha z).mpr hy,(respects t m p E a ha z).mpr he⟩,rfl⟩

theorem short {r : (ask t m p E a ha).Reply} {z}
    (hz : restore t m p E a ha r = some z) :
    z.generators.length ≤ (t.points+t.points)^2 := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hz
  rw [GeneratorCoset.project,List.length_map]
  exact Filter.length _ _ _ _ _ hu

end GI.LogSquared.Cyclic
