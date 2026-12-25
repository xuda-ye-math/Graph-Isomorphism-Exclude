module

public import GIReduce.Bound.Ordinary.Matching.Slots

@[expose] public section

/-!
# A pretest for the diagonal reduction

This sufficient condition is evaluated before the upper quotient
has been solved. It only needs each original side and its image
on slots. A separate implication uses the actual upper agreement.
-/

namespace GI.Faithful.Ordinary.Matching

open GI.Faithful.Layer GI.FiniteAlgebra.Transport

variable {G : Type} [Group G] {d m s n : ℕ} (u : G →* Perm m) (hu : Function.Injective u)
    (σ : G →* Perm s) (ψ : G →* Perm n) (a : GeneratorCoset G)

def kernel := (Lifts.compute u (MonoidHom.id _) hu (fun _ _ e => e) σ a.generators).kernel

def determined : Bool := (kernel u hu σ a).all fun g => decide (ψ g = 1)

theorem determined_iff : determined u hu σ ψ a = true ↔
    listGroup a.generators ⊓ σ.ker ≤ ψ.ker := by
  have hk : listGroup (kernel u hu σ a) = listGroup a.generators ⊓ σ.ker :=
    (Lifts.compute u (MonoidHom.id _) hu (fun _ _ e => e) σ a.generators).kernel_eq
  rw [← hk,listGroup,Subgroup.closure_le]
  simp only [determined,List.all_eq_true,decide_eq_true_eq]
  exact Iff.rfl

theorem kernel_size : (kernel u hu σ a).length ≤ a.generators.length + (s+m)*(m+s) :=
  Lifts.kernelList_length _ _ hu _ _

variable (t : TopQuestion d) (U : Slice t.J) (z : t.Pairs)
    (x : GeneratorCoset (t.Source × t.Source))

theorem homogeneous (hz : t.Valid U z) (hx : z.answer = some x) :
    listGroup x.generators = pairedSubgroup (t.quotient U)
      (listGroup t.left.generators) (listGroup t.right.generators) := by
  have he : x.solutions = pairedSet (t.quotient U) t.left.solutions t.right.solutions := by
    ext g
    have h := hz g
    rw [hx] at h
    exact h
  have hp : x.rep ∈ pairedSet (t.quotient U) t.left.solutions t.right.solutions :=
    he ▸ (show x.rep ∈ x.solutions from mem_rightSet_self _ _)
  rw [GeneratorCoset.solutions,GeneratorCoset.solutions,GeneratorCoset.solutions,
    paired_coset _ _ _ _ _ _ hp] at he
  ext g
  rw [← mul_mem_rightSet g x.rep,he,mul_mem_rightSet]

variable {j : Internal d} (F : Frame j) (hd : 5 ≤ d)
    (ψ : (j.single hd).Source →* Perm n)

def ready : Bool :=
  let t := j.single hd
  determined t.faithful t.faithful_injective (slots F hd) ψ t.left &&
    determined t.faithful t.faithful_injective (slots F hd) ψ t.right

abbrev check (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source)) :=
  compare (j.single hd).faithful (j.single hd).faithful_injective
    (top F hd) (top_class F hd) ψ x

theorem ready_uniform (hr : ready F hd ψ = true)
    {U : Slice (j.single hd).J} (hu : U.group ≤ F.kernel)
    (z : (j.single hd).Pairs) (hz : (j.single hd).Valid U z)
    (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source))
    (hx : z.answer = some x) : (check F hd ψ x).Uniform := by
  simp only [ready,Bool.and_eq_true,determined_iff] at hr
  rw [check,uniform_iff,homogeneous _ _ z x hz hx]
  intro g hg he
  have ha : slots F hd g.1 = 1 := he
  have hb : slots F hd g.2 = 1 := (slots_agree F hd U hu
    ((mem_equalPairs _ _ _).mp hg.2)).symm.trans ha
  exact (show ψ g.1 = 1 from hr.1 ⟨hg.1.1,ha⟩).trans
    (show ψ g.2 = 1 from hr.2 ⟨hg.1.2,hb⟩).symm

theorem top_order (x : GeneratorCoset ((j.single hd).Source × (j.single hd).Source)) :
    Nat.clog 2 (Nat.card (check F hd ψ x).Q) ≤ F.topLog :=
  (Nat.clog_mono_right 2 (Subgroup.card_le_of_le
    ((check F hd ψ x).subgroup.trans (top_le F hd)))).trans (slots_le F)

end GI.Faithful.Ordinary.Matching
