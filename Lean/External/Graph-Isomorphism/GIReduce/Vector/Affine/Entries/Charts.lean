module

public import GIReduce.Vector.Affine.Entries.Presentation

@[expose] public section

/-!
# Permutation representations of a local affine image

For a small factor we number its elements. For a large factor we
compute the action on its natural letters. In either representation
the kernel centralizes the factor and fixes all local affine points.
-/

namespace GI.Vector.Affine.Job.Seed

open GI.FiniteAlgebra Transport Service ChiefStep Subgroup Tables.Fixed

universe v
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,v} p P d} {x : Job N} (w : x.Seed)

open Equiv Tables.Label.Decode

variable [DecidableEq P] (i : w.Index)

structure Chart where
  n : ℕ
  positive : 0 < n
  map : w.labels.stabilizer i →* Perm (Fin n)
  kernel : map.ker ≤ (w.localAction i).toPerm.ker

variable {a : ℕ}

theorem large_order (h : Simple.ExceptionalAut.{0} d a) (ht : cap d a < w.order i) :
    w.Large i := by
  apply w.overflow_large i h
  rw [w.exact_order] at ht
  exact ht.trans_le (Nat.card_le_card_of_injective _ Simple.conj_injective)

theorem small_aut (h : Simple.ExceptionalAut.{0} d a) (ht : w.order i ≤ cap d a) :
    Nat.card (MulAut (w.image i)) ≤ 2 * cap d a := by
  rcases h.dichotomy (w.embeds_image i) with hb | ⟨m,hm,_,⟨e⟩⟩
  · exact hb.trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [w.exact_order,Nat.card_congr e.toEquiv] at ht
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h' : 7 ≤ Nat.card (Fin m) := by rwa [Nat.card_fin]
  rw [Nat.card_congr (MulAut.congr e).toEquiv]
  refine (Nat.card_le_card_of_surjective _ (Alternating.conjugation_bijective h').surjective).trans ?_
  rw [← two_mul_nat_card_alternatingGroup]
  exact Nat.mul_le_mul_left _ ht

def smallEmbedding : MulAut (w.image i) →* Perm (Fin (w.order i)) :=
  (w.enumerate i).permCongrHom.toMonoidHom.comp (MulAut.toPerm _)

theorem smallEmbedding_injective : Function.Injective (w.smallEmbedding i) :=
  (w.enumerate i).permCongrHom.injective.comp (fun _ _ he => MulEquiv.ext fun g =>
    DFunLike.congr_fun he g)

variable (hs : N.action.Simple) (hn : ¬ Principal N.action x.f)

def regularChart : w.Chart i where
  n := w.order i
  positive := (w.exact_order i).symm ▸ Nat.card_pos
  map := (w.smallEmbedding i).comp (w.conjugation i)
  kernel := by
    rw [MonoidHom.ker_comp_of_injective _ _ (w.smallEmbedding_injective i)]
    exact w.factors_through i hs hn

namespace Natural

variable {w i} (t : w.Natural i)

omit [DecidableEq P] in
theorem seven : 7 ≤ t.n := le_trans (by decide) t.large

def letters : MulAut (w.image i) →* Perm (Fin t.n) :=
  (decode t.seven).comp (MulAut.congr t.model).toMonoidHom

omit [DecidableEq P] in
theorem letters_injective : Function.Injective t.letters :=
  (show Function.Injective (decode t.seven) from
    Function.LeftInverse.injective (g := MulAut.conjNormal) (right t.seven)).comp
    (MulAut.congr t.model).injective

omit [DecidableEq P] in
theorem letters_inner (g : w.image i) : t.letters (MulAut.conj g) = (t.model g).val := by
  have he : MulAut.congr t.model (MulAut.conj g) = MulAut.conj (t.model g) := by
    apply MulEquiv.ext
    intro b
    simp [MulAut.congr_apply,MulAut.conj_apply]
  change decode t.seven (MulAut.congr t.model _) = _
  rw [he,← MulAut.conjNormal_val,decode_conj]

def chart : w.Chart i where
  n := t.n
  positive := lt_of_lt_of_le (by decide) t.large
  map := t.letters.comp (w.conjugation i)
  kernel := by
    rw [MonoidHom.ker_comp_of_injective _ _ t.letters_injective]
    exact w.factors_through i hs hn

end Natural
end GI.Vector.Affine.Job.Seed
