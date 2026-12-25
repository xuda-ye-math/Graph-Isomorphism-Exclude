module

public import Isomorphism.First.Quartic.Ordinary.Affine.Singleton
public import Isomorphism.First.Quartic.Projection.Cyclic.Pairs

@[expose] public section

/-!
# A single ordinary affine query

An absent input supplies the identity coset to the uniform formula.
The input tag suppresses this result. On a present input the upper
agreement condition makes the compact coset a valid affine site.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Affine

variable {phase : Phase}

open GI.RAM GI.RAM.QuarticProjection GI.Faithful GI.Faithful.Layer

variable (x : Sample)

abbrev model : Listed.Model :=
  letI := x.t.J.eqDenote
  letI := x.t.J.enumeration
  { S := x.t.Source
    H := x.t.J.cover.denote
    Y := x.t.Space
    source := inferInstance
    base := inferInstance
    eqS := inferInstance
    eqY := inferInstance
    finite := inferInstance
    q := x.t.q
    n := x.t.points
    w := x.t.target
    u := x.t.faithful
    inj := x.t.faithful_injective
    R := x.t.anchors }

theorem model_eq : model x = Listed.model x.t := rfl

def index : Fin x.t.q := ⟨0,x.t.positive⟩

theorem unique : (Finset.univ : (model x).SetOfSlots) = {index x} := by
  ext i
  have hs : ∀ a b : Fin 1, a = b := fun _ _ => Subsingleton.elim _ _
  exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (hs i (index x)))

variable (B U : x.Slice) (z : x.t.Pairs)

def arg : (model x).Pair := z.answer.getD ⟨[],1⟩

def input := (model x).compact (arg x z)

variable (hs : SolvableSection B.group U.group) (v : B.VectorLayer U)
    (ok : ∀ a, z.answer = some a → x.t.agrees U a)

include ok in
theorem inside :
    (arg x z).solutions ⊆ matched (x.t.quotient B) (B.passage U v.strict.le) := by
  intro y hy
  unfold arg at hy
  cases he : z.answer with
  | none =>
    rw [he] at hy
    change y * (1 : x.t.Source × x.t.Source)⁻¹ ∈ listGroup [] at hy
    have h : y = 1 := by simpa [listGroup] using hy
    exact h.symm ▸ (matched _ _).one_mem
  | some a =>
    rw [he] at hy
    exact ok a he y hy

include ok in
theorem site : Site (x.t.quotient B) (B.passage U v.strict.le) (index x) (input x z) :=
  (ready_leaf (model x) (index x) (unique x) (arg x z) (inside x B U z v ok)).1

private theorem short_model (M : Listed.Model) [Finite M.S] (a : M.Pair) :
    2^(M.compact a).generators.length ≤ Nat.card (M.S × M.S) :=
  GI.Position.Equalizer.compact_short _ (GI.Position.Equalizer.member_spec M.R) a

theorem small : 2^(input x z).generators.length ≤ Nat.card (x.t.Source × x.t.Source) :=
  short_model (model x) (arg x z)

def output :=
  (x.t.leaves B U hs v (index x) (input x z) (site x B U z v ok) (small x z)).data.answer

def result := (model x).answer ((model x).shorten (output x B U z hs v ok))

theorem fixed :
    (fixedRun x.t.pairDomain (x.t.leaves B U hs v) (arg x z) (inside x B U z v ok)).data.answer =
      (model x).shorten (output x B U z hs v ok) :=
  fixed_one (model x) (index x) (unique x) (arg x z) (inside x B U z v ok)
    x.t.pairDomain (x.t.leaves B U hs v) rfl

private theorem present (a : (model x).Pair) (ha : x.t.agrees U a) (he : arg x z = a) :
    result x B U z hs v ok = (model x).answer
      (fixedRun x.t.pairDomain (x.t.leaves B U hs v) a (fun _ hy => ha _ hy)).data.answer := by
  subst a
  rw [result, ← fixed]

theorem select (h : B.group ≤ U.group) :
    (if (Cyclic.pairs x.t z).headD false then result x B U z hs v ok else [false]) =
      Cyclic.pairs x.t (x.t.nextPair B U h (.linear (cap := (x.threshold phase)) hs v) z) := by
  unfold Cyclic.pairs TopQuestion.nextPair
  cases he : z.answer with
  | none => rfl
  | some a =>
    have ha := ok a he
    simp only [dite_eq_left ha]
    exact present x B U z hs v ok a ha (by rw [arg,he]; rfl)

end GI.Quartic.Large.Linear.Engine.Affine
