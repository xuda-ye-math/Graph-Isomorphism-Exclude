module

public import GITheory.Group.Sift.Rebuild

@[expose] public section

/-!
# Normal closure by bounded generator enlargement

Adjoin the conjugates of the current list by each ambient generator
and its inverse. Compress after every pass using the verified stabilizer
chain. A stationary subgroup is normal. A strict enlargement doubles the
order, so the square of the faithful degree bounds the number of passes.
-/

namespace GI

variable {G X : Type*} [Group G]

theorem card_le_degree_pow [Finite X] (ρ : RightAction G X) (hf : Function.Injective ρ.toPerm) :
    Nat.card G ≤ 2 ^ (Nat.card X * Nat.card X) := by
  calc
    _ ≤ Nat.card (Equiv.Perm X) := Nat.card_le_card_of_injective _ hf
    _ = (Nat.card X).factorial := Nat.card_perm
    _ ≤ Nat.card X ^ Nat.card X := Nat.factorial_le_pow _
    _ ≤ (2 ^ Nat.card X) ^ Nat.card X := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = _ := (pow_mul ..).symm

/-- Uniform bound for any generator procedure that can stop growing
only upon reaching its intended subgroup. -/
theorem subgroup_ascent [Finite G] (F : ℕ → Subgroup G) (B : Subgroup G) {m : ℕ}
    (hcard : Nat.card G ≤ 2 ^ m)
    (hgrow : ∀ i, F i ≤ F (i+1)) (hle : ∀ i, F i ≤ B)
    (hdone : ∀ i, F (i+1) ≤ F i → B ≤ F i) : F m = B := by
  refine le_antisymm (hle m) ?_
  by_contra h
  have hmono := monotone_nat_of_le_succ hgrow
  have hlt (i : ℕ) (hi : i ≤ m) : F i < F (i+1) :=
    lt_of_le_not_ge (hgrow i) (fun he => h ((hdone i he).trans (hmono hi)))
  have hpow (i : ℕ) (hi : i ≤ m+1) : 2 ^ i ≤ Nat.card (F i) := by
    induction i with
    | zero => exact Nat.card_pos
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (subgroup_doubles (hlt i (by omega)))
  have hbad := (hpow (m+1) le_rfl).trans ((F _).card_le_card_group.trans hcard)
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self m)).not_ge hbad

namespace NormalList

/-- One pass before compression. -/
def expand (ambient s : List G) : List G :=
  s ++ (Sift.letters ambient).flatMap fun a => s.map fun b => a * b * a⁻¹

theorem expand_length (ambient s : List G) :
    (expand ambient s).length = s.length + 2 * ambient.length * s.length := by
  simp [expand, List.length_flatMap]

theorem expand_contains (ambient s : List G) : listGroup s ≤ listGroup (expand ambient s) :=
  Subgroup.closure_mono (fun _ h => List.mem_append_left _ h)

theorem expand_le (ambient s : List G) {K : Subgroup G} [hn : K.Normal]
    (hs : listGroup s ≤ K) : listGroup (expand ambient s) ≤ K := by
  apply (Subgroup.closure_le _).mpr
  intro g hg
  rcases List.mem_append.mp (show g ∈ expand ambient s from hg) with h | h
  · exact hs (Subgroup.subset_closure h)
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact hn.conj_mem b (hs (Subgroup.subset_closure hb)) a

/-- It suffices to check both directions of conjugation on the supplied
letters. The subgroup homomorphism extends this to all words. -/
theorem normal_of_fixed (ambient s : List G) (ha : listGroup ambient = ⊤)
    (h : listGroup (expand ambient s) ≤ listGroup s) : (listGroup s).Normal := by
  have hconj (a : G) (ha' : a ∈ Sift.letters ambient) (b : G) (hb : b ∈ listGroup s) :
      a * b * a⁻¹ ∈ listGroup s := by
    have hle : listGroup s ≤ (listGroup s).comap (MulAut.conj a).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro y hy
      exact h (Subgroup.subset_closure (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨a, ha', List.mem_map.mpr ⟨y, hy, rfl⟩⟩)))
    exact hle hb
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  rw [← ha]
  apply (Subgroup.closure_le _).mpr
  intro a ha'
  apply Subgroup.mem_normalizer_iff.mpr
  intro b
  refine ⟨hconj a (List.mem_append_left _ ha') b, ?_⟩
  intro hb
  have hinv : a⁻¹ ∈ Sift.letters ambient := List.mem_append_right _ (List.mem_map_of_mem ha')
  simpa [mul_assoc] using hconj _ hinv _ hb

variable (ρ : RightAction G X) [Fintype X] [DecidableEq X] [DecidableEq G]
  (points : List X) (ambient s : List G)

def stages : ℕ → List G
  | 0 => compressWith (Sift.fastMember ρ points) s
  | n+1 => compressWith (Sift.fastMember ρ points) (expand ambient (stages n))

def compute := stages ρ points ambient s (Fintype.card X * Fintype.card X)

variable (hρ : Function.Injective ρ.toPerm) (hx : ∀ x, x ∈ points)
include hρ hx

theorem length_le (n : ℕ) :
    (stages ρ points ambient s n).length ≤ Nat.card X * Nat.card X := by
  cases n <;> rw [stages] <;> exact (Sift.fastCompress_correct ρ hρ points hx _).2

theorem working_length_le (n : ℕ) :
    (expand ambient (stages ρ points ambient s n)).length ≤
      Nat.card X * Nat.card X + 2 * ambient.length * (Nat.card X * Nat.card X) := by
  rw [expand_length]
  have h := length_le ρ points ambient s hρ hx n
  exact Nat.add_le_add h (Nat.mul_le_mul_left _ h)

theorem correct (ha : listGroup ambient = ⊤) :
    listGroup (compute ρ points ambient s) = Subgroup.normalClosure {x | x ∈ s} := by
  have : Finite G := Finite.of_injective ρ.toPerm hρ
  let F := fun i => listGroup (stages ρ points ambient s i)
  have hzero : F 0 = listGroup s := (Sift.fastCompress_correct ρ hρ points hx _).1
  have hnext (i : ℕ) : F (i+1) = listGroup (expand ambient (stages ρ points ambient s i)) :=
    (Sift.fastCompress_correct ρ hρ points hx _).1
  have hmono (i : ℕ) : F i ≤ F (i+1) := by rw [hnext]; exact expand_contains _ _
  have hb := card_le_degree_pow ρ hρ
  rw [Nat.card_eq_fintype_card (α := X)] at hb
  apply subgroup_ascent F _ hb hmono
  · intro i
    induction i with
    | zero => rw [hzero]; exact Subgroup.closure_le_normalClosure
    | succ i ih => rw [hnext]; exact expand_le _ _ ih
  · intro i hi
    rw [hnext] at hi
    have hn := normal_of_fixed ambient (stages ρ points ambient s i) ha hi
    have hle : listGroup s ≤ F i := hzero.symm.le.trans
      (monotone_nat_of_le_succ hmono (Nat.zero_le i))
    exact Subgroup.normalClosure_le_normal ((Subgroup.closure_le _).mp hle)

end NormalList

end GI
