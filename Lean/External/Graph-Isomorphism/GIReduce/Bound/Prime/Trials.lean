module

public import GITheory.Bound.Prime.Scalar
public import GIReduce.Bound.Layers.Atom

@[expose] public section

/-!
# A polynomial list of candidates for a strict normal split

Try the upper generators, their powers through the degree of the
permutation cover, and the differences of their conjugates from
those powers. The trial uses a normal closure and two containment
tests on generator lists.
-/

namespace GI.Faithful.Layer.Slice

variable {d : ℕ} {J : TopBase d} (B U : Slice J)

def powers := (U.gens ×ˢ List.range (J.degree+1)).map fun x => x.1 ^ x.2

def differences :=
  (J.cover.generators ×ˢ (U.gens ×ˢ List.range (J.degree+1))).map fun x =>
    (x.1 * x.2.1 * x.1⁻¹) / (x.2.1 ^ x.2.2)

def trials := U.gens ++ U.powers ++ U.differences

theorem trials_length : U.trials.length =
    U.gens.length + U.gens.length * (J.degree+1) +
      J.cover.generators.length * (U.gens.length * (J.degree+1)) := by
  simp only [trials,powers,differences,List.length_append,List.length_map,
    List.length_product,List.length_range]

theorem trials_contains {u : J.cover.group} (hu : u ∈ U.gens) : u ∈ U.trials :=
  List.mem_append_left _ (List.mem_append_left _ hu)

theorem trials_power {u : J.cover.group} (hu : u ∈ U.gens) {k : ℕ} (hk : k ≤ J.degree) :
    u ^ k ∈ U.trials :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(u,k),List.mem_product.mpr ⟨hu,List.mem_range.mpr (Nat.lt_succ_of_le hk)⟩,rfl⟩))

theorem trials_difference {u g : J.cover.group} (hu : u ∈ U.gens) (hg : g ∈ J.cover.generators)
    {k : ℕ} (hk : k ≤ J.degree) : (g*u*g⁻¹) / u^k ∈ U.trials :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(g,u,k),List.mem_product.mpr
    ⟨hg,List.mem_product.mpr ⟨hu,List.mem_range.mpr (Nat.lt_succ_of_le hk)⟩⟩,rfl⟩)

def passes (x : J.cover.group) := U.contains x && !B.contains x && !U.included (B.grow x)

theorem passes_iff (x : J.cover.group) :
    B.passes U x ↔ x ∈ U.group ∧ x ∉ B.group ∧ ¬ U.group ≤ (B.grow x).group := by
  simp only [passes,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,contains_iff,included_iff,and_assoc]

def splitAt := U.trials.find? (B.passes U)

theorem split_strict (h : B.group ≤ U.group)
    {x : J.cover.group} (he : B.splitAt U = some x) :
    B.group < (B.grow x).group ∧ (B.grow x).group < U.group := by
  obtain ⟨hu,hb,hn⟩ := (B.passes_iff U x).mp (List.find?_some he)
  exact ⟨lt_of_le_not_ge (B.le_grow _) (fun hh => hb (hh (B.mem_grow x))),
    lt_of_le_not_ge (B.grow_le h hu) hn⟩

theorem spans_trial (hf : B.splitAt U = none)
    {x : J.cover.group} (hx : x ∈ U.trials) (hu : x ∈ U.group) (hb : x ∉ B.group) :
    U.group ≤ (B.grow x).group := by
  by_contra h
  exact List.find?_eq_none.mp hf _ hx ((B.passes_iff U _).mpr ⟨hu,hb,h⟩)

theorem forced (hf : B.splitAt U = none) {M : Subgroup J.cover.group} [M.Normal]
    (hl : B.group ≤ M) (hh : M < U.group) {x : J.cover.group}
    (hx : x ∈ U.trials) (hm : x ∈ M) : x ∈ B.group := by
  by_contra hn
  exact hh.not_ge ((B.spans_trial U hf hx (hh.le hm) hn).trans (B.grow_le hl hm))

end GI.Faithful.Layer.Slice
