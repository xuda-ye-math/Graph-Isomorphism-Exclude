module

public import GITheory.Group.Height.Outer.Geck.Positive.Period

@[expose] public section

/-!
# Commutation of the folded reflections

The simple reflections in an orbit commute since distinct orbit
mates are orthogonal. Conjugating the product by the diagram permutes
its factors. Thus the folded group commutes with the diagram on roots.
-/

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {e : ℕ} [Finite ι]

theorem orbit_mem_pow (D : Diagram b) (i j : ι) (n : ℕ) :
    (D.root ^ n) j ∈ orbit D i ↔ j ∈ orbit D i := by
  rw [mem_orbit_cycle, mem_orbit_cycle, Equiv.Perm.sameCycle_pow_right]

theorem orbit_mem_root (D : Diagram b) (i j : ι) : D.root j ∈ orbit D i ↔ j ∈ orbit D i := by
  simpa using orbit_mem_pow D i j 1

theorem orbit_support (D : Diagram b) {i j : ι} (hi : i ∈ b.support) (hj : j ∈ orbit D i) :
    j ∈ b.support := by
  obtain ⟨n, rfl⟩ := (mem_orbit_iff D i j).mp hj
  rw [← diagramPower_root]
  exact ((diagramPower D n).support i).mp hi

theorem orbitList_perm (D : Diagram b) (i : ι) :
    (orbitList D i).Perm ((orbitList D i).map D.root) := by
  apply (List.perm_ext_iff_of_nodup (orbitList_nodup D i)
    ((orbitList_nodup D i).map D.root.injective)).mpr
  intro j
  obtain ⟨k, rfl⟩ := D.root.surjective j
  rw [List.mem_map_of_injective D.root.injective, mem_orbitList, mem_orbitList, orbit_mem_root]

omit [Finite ι] in
theorem reflect_orthogonal {i j : ι} (hp : P.pairing j i = 0) :
    P.reflectionPerm i j = j := by
  apply P.root.injective
  rw [P.root_reflectionPerm, P.reflection_apply_root, hp, zero_smul, sub_zero]

omit [Finite ι] in
theorem ofIdx_commute {i j : ι} (hp : P.pairing j i = 0) :
    Commute (weylGroup.ofIdx P i) (weylGroup.ofIdx P j) := by
  change _ * _ = _ * _
  rw [mul_ofIdx, ofIdx_perm, reflect_orthogonal hp]

variable [P.IsReduced]

theorem orbit_commute (h : TwistedType b e) (D : Diagram b) (i : ι) :
    ((orbitList D i).map (weylGroup.ofIdx P)).Pairwise Commute := by
  rw [List.pairwise_map]
  apply (orbitList_nodup D i).pairwise_of_forall_ne
  intro j hj k hk hne
  exact ofIdx_commute ((orb D i).pairing_zero h
    ((mem_orbitList D i k).mp hk) ((mem_orbitList D i j).mp hj) hne.symm)

theorem orbitReflection_eq_prod (h : TwistedType b e) (D : Diagram b) (i : ι)
    {l : List ι} (hn : l.Nodup) (hl : ∀ j, j ∈ l ↔ j ∈ orbit D i) :
    orbitReflection D i = (l.map (weylGroup.ofIdx P)).prod := by
  have he := (List.perm_ext_iff_of_nodup (orbitList_nodup D i) hn).mpr
    (fun j => (mem_orbitList D i j).trans (hl j).symm)
  exact (he.map _).prod_eq' (orbit_commute h D i)

theorem orbitReflection_inv (h : TwistedType b e) (D : Diagram b) (i : ι) :
    (orbitReflection D i)⁻¹ = orbitReflection D i := by
  unfold orbitReflection
  rw [List.prod_inv_reverse, List.map_map]
  simp only [Function.comp_def, ofIdx_inv]
  exact ((List.reverse_perm _).symm.prod_eq' (orbit_commute h D i)).symm

theorem orbitReflection_eq (h : TwistedType b e) (D : Diagram b) {i j : ι}
    (hj : j ∈ orbit D i) : orbitReflection D j = orbitReflection D i := by
  exact orbitReflection_eq_prod h D j (orbitList_nodup D i)
    (fun k => by rw [mem_orbitList, (orbit_eq_iff D i j).mpr hj])

omit [Finite ι] [P.IsReduced] in
theorem diagram_reflection_list (D : Diagram b) (l : List ι) (j : ι) :
    P.weylGroupToPerm (((l.map D.root).map (weylGroup.ofIdx P)).prod) (D.root j) =
      D.root (P.weylGroupToPerm ((l.map (weylGroup.ofIdx P)).prod) j) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply,
      ofIdx_perm, ih, D.reflect]

theorem orbitReflection_commutes (h : TwistedType b e) (D : Diagram b) (i j : ι) :
    P.weylGroupToPerm (orbitReflection D i) (D.root j) =
      D.root (P.weylGroupToPerm (orbitReflection D i) j) := by
  have he := ((orbitList_perm D i).map _).prod_eq' (orbit_commute h D i)
  exact (congrArg (fun w => P.weylGroupToPerm w (D.root j)) he).trans
    (diagram_reflection_list D (orbitList D i) j)

theorem folded_commutes (h : TwistedType b e) (D : Diagram b) {w : P.weylGroup}
    (hw : w ∈ folded D) (j : ι) :
    P.weylGroupToPerm w (D.root j) = D.root (P.weylGroupToPerm w j) := by
  induction hw using Subgroup.closure_induction generalizing j with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact orbitReflection_commutes h D i j
  | one => simp
  | mul u v _ _ hu hv => rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, hu]
  | inv u _ hu =>
    apply (P.weylGroupToPerm u).injective
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, hu]
    apply congrArg D.root
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

end GI.Geck.Bruhat
