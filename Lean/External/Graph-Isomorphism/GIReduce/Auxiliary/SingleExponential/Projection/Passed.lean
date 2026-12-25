module

public import GIReduce.Auxiliary.Projection.Round

@[expose] public section

/-!
# Pointwise description of a successful projected test

The same selected unit occurs at each original label. Normalizing
the list is right multiplication by the inverse of the identity
correction. No trace of changes of generators is required.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Projected

open GI.Auxiliary.Projection GI.Position.Batches GI.FiniteAlgebra Module MulOpposite

variable {F V G H : Type*} [Field F] [Group G] [Group H] [AddCommGroup V] [Module F V]
    {A : Side F G V} {B : Side F H V} {x : V} {S : Stage A.operators B.operators x}
    {p m n r k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] [DecidableEq F]
    (d : Basis (Fin k) (ZMod p) F) (b : Basis (Fin n) F V)
    (a : Basis (Fin m) F A.coeff) (c : Basis (Fin r) F S.E)
    (y : V) (l : List G) (hl : listGroup l = ⊤)

def ok :=
  (Side.firstUnit d b A a c x y 1).isSome = true ∧
    ∀ j : Fin l.length, (Side.firstUnit d b A a c x y (l.get j)).isSome = true

theorem batch_ok :
    (Stage.batch d b a c y l).isSome = true ↔
      ∀ j : Fin l.length, (Side.firstUnit d b A a c x y (l.get j)).isSome = true := by
  rw [Stage.batch_iff]
  constructor
  · exact fun h j => (Side.firstUnit_iff (A := A) d b a c x y _ (S.cross.right _)).mpr
      (h _ (List.get_mem _ _))
  intro h g hg
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
  exact (Side.firstUnit_iff (A := A) d b a c x y _ (S.cross.right _)).mp (h j)

def corrected (u : A.coeffˣ) (g : G) (v : A.coeffˣ) :=
  (A.matrix (g,v) * (A.matrix (1,u))⁻¹).val

theorem batch_map (u : A.coeffˣ) (t : List A.Pair) (he : Stage.batch d b a c y l = some t) :
    l.map (fun g => (Side.firstUnit d b A a c x y g).map (corrected (A := A) u g)) =
      t.map (fun s => some (A.matrix (s * (1,u)⁻¹)).val) := by
  induction l generalizing t with
  | nil =>
    rw [Stage.batch,Option.some.injEq] at he
    subst t
    rfl
  | cons g l ih =>
    rw [Stage.batch] at he
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [List.map_cons,List.map_cons,hv,Option.map_some,ih _ hw,map_mul,map_inv]
    rfl

variable [Finite (RowEnd F V)]

theorem pass_exists (h : ok d b a c y l) :
    ∃ t, Stage.trial d b a c y l hl = Stage.Trial.pass t := by
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ((batch_ok d b a c y l).mpr h.2)
  unfold Stage.trial
  split
  · next hn => simp [hu] at hn
  split
  · next hn => simp [hw] at hn
  exact ⟨_,rfl⟩

theorem failure (h : ¬ ok d b a c y l) :
    ∃ t, Stage.trial d b a c y l hl = Stage.Trial.proper t := by
  have missing : A.question S.E x y ≠ Set.univ := by
    intro hall
    apply h
    have all (g : G) := (Side.firstUnit_iff (A := A) d b a c x y g (S.cross.right _)).mpr
      (hall.symm ▸ Set.mem_univ _)
    exact ⟨all 1,fun _ => all _⟩
  refine ⟨missing,?_⟩
  unfold Stage.trial
  split
  · rfl
  next u hu =>
    split
    · rfl
    next w hw =>
      exact (h ⟨Option.isSome_iff_exists.mpr ⟨_,hu⟩,(batch_ok d b a c y l).mp
        (Option.isSome_iff_exists.mpr ⟨_,hw⟩)⟩).elim

theorem passes (t : S.Passes y l) (he : Stage.trial d b a c y l hl = Stage.Trial.pass t) :
    Side.firstUnit d b A a c x y 1 = some t.unit ∧
      l.map (fun g => (Side.firstUnit d b A a c x y g).map (corrected (A := A) t.unit g)) =
        t.lifts.matrices.map some := by
  unfold Stage.trial at he
  split at he
  · contradiction
  next u hu =>
    split at he
    · contradiction
    next w hw =>
      cases he
      refine ⟨hu,?_⟩
      refine (batch_map d b a c y l u w hw).trans ?_
      simp only [Stage.normalizeLifts,Side.Lifts.matrices,List.map_map,Function.comp_def]

end GI.Auxiliary.SingleExponential.Projected
