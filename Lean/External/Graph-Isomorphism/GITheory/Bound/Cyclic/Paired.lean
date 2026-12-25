module

public import GITheory.Bound.Cyclic.Lifts

@[expose] public section

/-!
# Recovering the correlated pair coset from a quotient answer

The quotient problem uses full preimages as its two inputs. Its
answer is a coset in the original permutation cover. Adjust the
representative and each generator separately in the two specified
subgroups, and restore the two restricted kernels independently.
-/

namespace GI.Faithful.Adjust

variable {G H X : Type} [Group G] [Group H] (f : G →* H) (ker : List G)
    (hk : listGroup ker = f.ker) (A B : GeneratorCoset G)

def enlarge : GeneratorCoset G := ⟨A.generators ++ ker,A.rep⟩

include hk in
theorem enlarge_exact :
    (enlarge ker A).solutions = f ⁻¹' (A.project f).solutions := by
  rw [GeneratorCoset.solutions,enlarge,listGroup_append,hk,GeneratorCoset.solutions,
    GeneratorCoset.project,listGroup_map,lift_coset,Subgroup.comap_map_eq]

variable (ρ : RightAction G X) (xs : List X) (hρ : Function.Injective ρ.toPerm)
    (hx : ∀ x, x ∈ xs) [Fintype X] [DecidableEq X]

def representative (x : G) := pick ker A.generators ρ xs (x * A.rep⁻¹) * A.rep

theorem rep_mem (x : G) : representative ker A ρ xs x ∈ A.solutions :=
  (mul_mem_rightSet _ _ _).mpr (inside _ _ _ _ _)

include hk hx hρ in
theorem rep_value (x : G) (h : f x ∈ (A.project f).solutions) :
    f (representative ker A ρ xs x) = f x := by
  rw [GeneratorCoset.solutions,GeneratorCoset.project,mem_rightSet,listGroup_map] at h
  have hm := pick_correct f ker hk A.generators ρ xs hρ hx (x * A.rep⁻¹)
    (by rw [map_mul,map_inv]; exact h)
  rw [representative,map_mul,hm,map_mul,map_inv,inv_mul_cancel_right]

def liftPair (z : GeneratorCoset G) : GeneratorCoset (G × G) where
  generators := z.generators.map (fun y =>
    (pick ker A.generators ρ xs y,pick ker B.generators ρ xs y)) ++
    productGenerators (kernel ker A.generators ρ xs) (kernel ker B.generators ρ xs)
  rep := (representative ker A ρ xs z.rep,representative ker B ρ xs z.rep)

variable (hf : Function.Surjective f)

include hf hk in
theorem project_exact (z : GeneratorCoset G)
    (hz : z.solutions = (enlarge ker A).solutions ∩ (enlarge ker B).solutions) :
    (z.project f).solutions = (A.project f).solutions ∩ (B.project f).solutions := by
  rw [GeneratorCoset.project_correct,hz,enlarge_exact f ker hk,enlarge_exact f ker hk,
    ← Set.preimage_inter,Set.image_preimage_eq _ hf]

include hk hx hρ in
theorem liftPair_exact (z : GeneratorCoset G)
    (hz : (z.project f).solutions = (A.project f).solutions ∩ (B.project f).solutions) :
    (liftPair ker A B ρ xs z).solutions = pairedSet f A.solutions B.solutions := by
  have hw : f z.rep ∈ (A.project f).solutions ∩ (B.project f).solutions :=
    hz ▸ (show f z.rep ∈ (z.project f).solutions from mem_rightSet_self _ _)
  have he := ((rightSet_eq_iff _ _ _ _).mp (hz.trans (rightSet_inter _ _ _ _ _ hw))).1
  simp only [GeneratorCoset.project,listGroup_map] at he
  let s := z.generators.map (fun y =>
    (pick ker A.generators ρ xs y,pick ker B.generators ρ xs y))
  have hs (x : G) (h : x ∈ z.generators) :
      f x ∈ (listGroup A.generators).map f ⊓ (listGroup B.generators).map f :=
    he ▸ Subgroup.mem_map_of_mem f (Subgroup.subset_closure h)
  have ha : ∀ y ∈ s, y ∈ pairedSubgroup f (listGroup A.generators) (listGroup B.generators) := by
    intro y hy
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
    exact ⟨⟨inside _ _ _ _ _,inside _ _ _ _ _⟩,
      (pick_correct f ker hk _ ρ xs hρ hx x (hs x hx').1).trans
        (pick_correct f ker hk _ ρ xs hρ hx x (hs x hx').2).symm⟩
  have hb : listGroup (s.map (f.comp (MonoidHom.fst G G))) =
      (listGroup A.generators).map f ⊓ (listGroup B.generators).map f := by
    unfold s
    rw [← he,← listGroup_map,List.map_map]
    exact congrArg listGroup (List.map_congr_left fun x hx' =>
      pick_correct f ker hk _ ρ xs hρ hx x (hs x hx').1)
  have hgen := pairedSubgroup_generators f _ _ s _ _ ha hb
    (kernel_correct f ker hk _ ρ xs hρ hx) (kernel_correct f ker hk _ ρ xs hρ hx)
  have hrep : (liftPair ker A B ρ xs z).rep ∈ pairedSet f A.solutions B.solutions :=
    ⟨rep_mem _ _ _ _ _,rep_mem _ _ _ _ _,(rep_value f ker hk _ ρ xs hρ hx _ hw.1).trans
      (rep_value f ker hk _ ρ xs hρ hx _ hw.2).symm⟩
  exact (congrArg (fun K => RightSet K (liftPair ker A B ρ xs z).rep) hgen).trans
    (paired_coset f _ _ _ _ _ hrep).symm

include hx hρ in
theorem liftPair_length (z : GeneratorCoset G) :
    (liftPair ker A B ρ xs z).generators.length ≤
      z.generators.length + A.generators.length + B.generators.length + 2 * ker.length +
      2 * ((xs.length + xs.length) * (Fintype.card X + Fintype.card X)) := by
  simp only [liftPair,productGenerators,List.length_append,List.length_map]
  have ha := kernel_length ker A.generators ρ xs hρ hx
  have hb := kernel_length ker B.generators ρ xs hρ hx
  omega

include hf hk in
theorem no_pair (h : (enlarge ker A).solutions ∩ (enlarge ker B).solutions = ∅) :
    pairedSet f A.solutions B.solutions = ∅ := by
  have he := congrArg (Set.image f) h
  rw [enlarge_exact f ker hk,enlarge_exact f ker hk,← Set.preimage_inter,
    Set.image_preimage_eq _ hf,Set.image_empty] at he
  rw [GeneratorCoset.project_correct,GeneratorCoset.project_correct,← paired_projection] at he
  exact Set.image_eq_empty.mp he

end GI.Faithful.Adjust
