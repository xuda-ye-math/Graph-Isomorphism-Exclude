module

public import GIReduce.Auxiliary.Common.Origin

@[expose] public section

/-!
# Reading the selected common lifts in order

The test for a history requires its value at the identity and on
the given generator list. On success the stored rows use the very
same selected units multiplied by the inverse of that first value.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.History

open GI.FiniteAlgebra GI.Position.Batches Module MulOpposite
open GI.Auxiliary.Projection GI.Auxiliary.Common GI.Auxiliary.Common.Regular

variable {F V M G : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring M] [Algebra F M] [Group G] [Finite M]
    {R : Regular F V M} {A : Side F G V}
    {C : Subalgebra F M} {d : Mˣ} (s : R.Supports A)
    (l : List G) (hl : listGroup l = ⊤) (f : R.Reader A C d)

def accepts := (f.get 1).isSome = true ∧ ∀ j : Fin l.length, (f.get (l.get j)).isSome = true

omit [Finite M] in
theorem accepts_iff : accepts l f ↔
    (f.get 1).isSome = true ∧ (f.batch l).isSome = true := by
  rw [accepts,f.some_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact (f.full _).mp (h j)
  exact fun h j => (f.full _).mpr (h _ (List.get_mem _ _))

theorem accepted (ha : accepts l f) :
    ∃ t, s.update l hl f = Supports.Trial.pass t := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ha.1
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ((accepts_iff l f).mp ha).2
  unfold Supports.update
  split
  · next hn => simp [hu] at hn
  split
  · next hn => simp [hw] at hn
  exact ⟨_,rfl⟩

theorem failed (ha : ¬ accepts l f) :
    ∃ t, s.update l hl f = Supports.Trial.proper t := by
  have missing : R.history C d A ≠ Set.univ := by
    intro hu
    have h (g : G) := (f.full g).mpr (hu.symm ▸ Set.mem_univ g)
    exact ha ⟨h _,fun _ => h _⟩
  refine ⟨missing,?_⟩
  unfold Supports.update
  split
  · rfl
  next u hu =>
    split
    · rfl
    next w hw =>
      exact (ha ((accepts_iff l f).mpr
        ⟨Option.isSome_iff_exists.mpr ⟨_,hu⟩,Option.isSome_iff_exists.mpr ⟨_,hw⟩⟩)).elim

def shifted (u v : Mˣ) := (v * u⁻¹).val

omit [Finite M] in
private theorem batch_map (u : Mˣ) (t : List (G × Mˣ)) (ht : f.batch l = some t) :
    l.map (fun g => (f.get g).map (shifted u)) = t.map (fun z => some (shifted u z.2)) := by
  induction l generalizing t with
  | nil =>
    rw [Reader.batch,Option.some.injEq] at ht
    subst t
    rfl
  | cons g l ih =>
    rw [Reader.batch] at ht
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.map_cons,List.map_cons,hv,Option.map_some,ih _ hw]

theorem output (t : s.Origin C d l) (he : s.update l hl f = Supports.Trial.pass t) :
    f.get 1 = some t.unit ∧
      l.map (fun g => (f.get g).map (shifted t.unit)) = t.lifts.rows.map some := by
  unfold Supports.update at he
  split at he
  · contradiction
  next u hu =>
    split at he
    · contradiction
    next w hw =>
      cases he
      refine ⟨hu,(batch_map l f u w hw).trans ?_⟩
      simp only [Supports.accepted,Supports.Lifts.rows,List.map_map,Function.comp_def,shifted]

end GI.Auxiliary.SingleExponential.History
