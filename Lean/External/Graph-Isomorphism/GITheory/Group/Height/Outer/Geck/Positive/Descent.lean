module

public import GITheory.Group.Height.Outer.Geck.Positive.OrbitSum

@[expose] public section

/-!
# Height descent by a simple diagram orbit

The product of orthogonal simple reflections subtracts the sum of their
pairings from height. Positive roots outside this orbit remain positive.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ}

theorem list_fixes {i : ι} (l : List ι) (h : ∀ j ∈ l, P.pairing i j = 0) :
    P.weylGroupToPerm (l.map (weylGroup.ofIdx P)).prod i = i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, ofIdx_perm,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    exact reflect_orthogonal (h j List.mem_cons_self)

theorem list_pairing {i : ι} (l : List ι) (h : ∀ j ∈ l, P.pairing j i = 0) (k : ι) :
    P.pairing (P.weylGroupToPerm (l.map (weylGroup.ofIdx P)).prod k) i = P.pairing k i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, ofIdx_perm, pairing_reflect,
      h j List.mem_cons_self, mul_zero, sub_zero]
    exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha))

variable [Finite ι] [P.IsReduced]

private theorem list_height (h : TwistedType b e) (D : Diagram b) (i : b.support)
    (l : List ι) (hn : l.Nodup) (hl : ∀ j ∈ l, j ∈ orbit D i) (k : ι) :
    b.height (P.weylGroupToPerm (l.map (weylGroup.ofIdx P)).prod k) =
      b.height k - (l.map (P.pairing k)).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    have ht (a) (ha : a ∈ l) := hl a (List.mem_cons_of_mem _ ha)
    have hu := hl j List.mem_cons_self
    have hp (a) (ha : a ∈ l) : P.pairing a j = 0 :=
      (orb D i).pairing_zero h (ht a ha) hu (fun he => hj (he ▸ ha))
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, ofIdx_perm,
      root_reflect_height, Base.height_one_of_mem_support (orbit_support D i.property hu),
      mul_one, list_pairing l hp k, ih hn ht, List.map_cons, List.sum_cons]
    omega

theorem orbitReflection_height (h : TwistedType b e) (D : Diagram b) (i : b.support) (j : ι) :
    b.height (P.weylGroupToPerm (orbitReflection D i) j) =
      b.height j - ∑ k ∈ orbit D i, P.pairing j k := by
  classical
  have he : (orbitList D i).toFinset = orbit D i := by
    ext k
    rw [List.mem_toFinset, mem_orbitList]
  rw [← he, List.sum_toFinset _ (orbitList_nodup D i)]
  exact list_height h D i _ (orbitList_nodup D i) (fun k => (mem_orbitList D i k).mp) j

private theorem list_isPos (h : TwistedType b e) (D : Diagram b) (i : b.support)
    (l : List ι) (hn : l.Nodup) (hl : ∀ j ∈ l, j ∈ orbit D i) {k : ι} (hk : b.IsPos k)
    (hne : k ∉ orbit D i) :
    b.IsPos (P.weylGroupToPerm (l.map (weylGroup.ofIdx P)).prod k) := by
  induction l with
  | nil => simpa using hk
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.mp hn
    have ht (a) (ha : a ∈ l) := hl a (List.mem_cons_of_mem _ ha)
    have hu := hl j List.mem_cons_self
    have hp (a) (ha : a ∈ l) : P.pairing j a = 0 :=
      (orb D i).pairing_zero h hu (ht a ha) (fun he => hj (he.symm ▸ ha))
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply, ofIdx_perm]
    refine isPos_reflect (⟨j, orbit_support D i.property hu⟩ : b.support) (ih hn ht) ?_
    intro he
    have he' : k = j := (P.weylGroupToPerm _).injective (he.trans (list_fixes l hp).symm)
    exact hne (he'.symm ▸ hu)

theorem orbitReflection_isPos (h : TwistedType b e) (D : Diagram b) (i : b.support)
    {j : ι} (hj : b.IsPos j) (hne : j ∉ orbit D i) :
    b.IsPos (P.weylGroupToPerm (orbitReflection D i) j) :=
  list_isPos h D i _ (orbitList_nodup D i) (fun k => (mem_orbitList D i k).mp) hj hne

theorem orbitReflection_self (h : TwistedType b e) (D : Diagram b) (i : ι) :
    P.weylGroupToPerm (orbitReflection D i) i = P.reflectionPerm i i := by
  classical
  let l := (orbitList D i).erase i
  have hp : (orbitList D i).Perm (i :: l) :=
    List.perm_cons_erase ((mem_orbitList D i i).mpr (mem_orbit D i))
  have hn := hp.nodup_iff.mp (orbitList_nodup D i)
  have hh : ∀ j, j ∈ i :: l ↔ j ∈ orbit D i := by
    intro j
    rw [← mem_orbitList]
    exact hp.mem_iff.symm
  rw [orbitReflection_eq_prod h D i hn hh, List.map_cons, List.prod_cons,
    map_mul, Equiv.Perm.mul_apply, ofIdx_perm]
  refine congrArg (P.reflectionPerm i) (list_fixes l fun j hj => ?_)
  exact (orb D i).pairing_zero h (mem_orbit D i)
    ((hh j).mp (List.mem_cons_of_mem _ hj)) (fun he => (List.nodup_cons.mp hn).1 (he.symm ▸ hj))

end GI.Geck.Bruhat
