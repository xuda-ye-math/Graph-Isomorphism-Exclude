module

public import GIReduce.Bound.Inflation.Factor

@[expose] public section

/-!
# Detecting the centralizer on a small permutation domain

Numbered factors act on all their elements. Large alternating factors
use their natural letters. Both detect the full transported automorphism
and therefore have precisely the same kernel inside the top quotient.
-/

namespace GI.Faithful.Layer.PerfectStep

open GI.ChiefStep GI.Simple GI.Tables.Label GI.Tables.Fixed GI.Tables.Fixed.Joint

variable {d a : ℕ} {J : TopBase d} {B U : Slice J} (w : PerfectStep B U)

structure Action (w : PerfectStep B U) (a : ℕ) where
  n : ℕ
  act : B.cover.denote →* Perm n
  kernel : act.ker = Subgroup.centralizer (B.factor U : Set B.cover.denote)
  degree : J.cyclicLifts = [] → n ≤ J.logIndex * (Scales.mk d).P ^ sparseExponent a 0

variable (v : w.context.Seed)

def numbered (h : v.order ≤ (Scales.mk d).P ^ sparseExponent a 0) : Action w a :=
  letI := v.number.decidableEq
  letI := section_normal (B := B.group) (U := U.group)
  let δ := conjugation v.split
  ⟨v.reps.length * v.order,
    (Factors.points δ (Sparse.marker v.number) (Sparse.nontrivial v.number) v.number).toPerm,
    (Factors.kernel _ _ _ _).trans (conjugation_kernel v.split),
    fun he => Nat.mul_le_mul (w.count_le v.split he) h⟩

def letters (a : ℕ) (hd : 5 ≤ d) {n : ℕ} (hn : 7 ≤ n) (f : v.T ≃* alternatingGroup (Fin n)) :
    Action w a :=
  letI : IsSimpleGroup (Decode.Alt n) := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; omega)
  letI : Group.IsPerfect (Decode.Alt n) := Alternating.perfect (by rw [Nat.card_fin]; omega)
  letI := section_normal (B := B.group) (U := U.group)
  let z := v.letters hn f
  let δ := conjugation z.coordinates
  ⟨v.reps.length * n,(Letters.points hn δ).toPerm,
    (Letters.kernel _ _).trans (conjugation_kernel z.coordinates),
    fun he => Nat.mul_le_mul (w.count_le v.split he)
      ((w.letter_bound v hd hn f).trans (((Nat.le_add_right _ 2).trans
        (Scales.mk d).degree_le_P).trans (Nat.le_self_pow (by unfold sparseExponent; omega) _)))⟩

theorem separate (D : Action w a) :
    Function.Injective ((B.passage U w.chief.strict.le).prod D.act) := by
  let := section_normal (B := B.group) (U := U.group)
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  have hu : g ∈ (B.passage U w.chief.strict.le).ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst hg)
  have hc : g ∈ D.act.ker := MonoidHom.mem_ker.mpr (congrArg Prod.snd hg)
  rw [B.kernel] at hu
  rw [D.kernel] at hc
  have he := w.chief.section_minimal.inf_eq_bot_or_le
    (N := Subgroup.centralizer (B.factor U : Set B.cover.denote))
  rcases he with he | he
  · exact Subgroup.mem_bot.mp (he ▸ (show g ∈ B.factor U ⊓
      Subgroup.centralizer (B.factor U : Set B.cover.denote) from ⟨hu,hc⟩))
  exact False.elim (w.nonabelian (isMulCommutative_iff.mpr fun x y =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp (he y.property) _ x.property)))

end GI.Faithful.Layer.PerfectStep
