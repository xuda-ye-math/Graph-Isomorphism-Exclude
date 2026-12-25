module

public import GITheory.Group.Height.Outer.Geck.Positive.Cartans
public import GITheory.Group.Height.Outer.Geck.Positive.Direction

@[expose] public section

/-!
# Simply laced pairings and diagram symmetries

Simple-root bounds extend to all roots by Weyl transport. Diagram
automorphisms preserve height, and their action on simple roots
determines their action on the whole root set.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base}

/-- The diagram automorphism obtained by taking a natural power. -/
def diagramPower (D : Diagram b) (n : ℕ) : Diagram b where
  d := D.d ^ n
  support i := by
    change i ∈ b.support ↔ Equiv.indexHom P (D.d ^ n) i ∈ b.support
    rw [map_pow]
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (D.support _)

theorem diagramPower_root (D : Diagram b) (n : ℕ) : (diagramPower D n).root = D.root ^ n :=
  map_pow (Equiv.indexHom P) D.d n

theorem root_reflect_height (b : P.Base) (j i : ι) :
    b.height (P.reflectionPerm j i) = b.height i - P.pairing i j * b.height j := by
  rw [← height_root, P.root_reflectionPerm, P.reflection_apply_root,
    height_sub b (root_span P i) (Submodule.smul_mem _ _ (root_span P j)),
    height_zsmul b (root_span P j), height_root, height_root]

variable [Finite ι] [P.IsReduced]

theorem laced_symmetric (h : SimplyLaced b) (i j : ι) : P.pairing i j = P.pairing j i := by
  let _ := Fintype.ofFinite ι
  obtain ⟨k, w, rfl⟩ := exists_simple_preimage b j
  obtain ⟨l, rfl⟩ := (P.weylGroupToPerm w).surjective i
  have he (a c : ι) : P.pairing (P.weylGroupToPerm w a) (P.weylGroupToPerm w c) =
      P.pairing a c := w.val.toHom.pairing
  rw [he, he, h.pairing l k]

theorem laced_long (h : SimplyLaced b) (i : ι) : Long P i := by
  let _ := Fintype.ofFinite ι
  obtain ⟨k, w, rfl⟩ := exists_simple_preimage b i
  intro j hj hm
  obtain ⟨l, rfl⟩ := (P.weylGroupToPerm w).surjective j
  have he : P.pairing (P.weylGroupToPerm w l) (P.weylGroupToPerm w k) =
      P.pairing l k := w.val.toHom.pairing
  rw [he]
  apply h.long k l (fun he' => hj (congrArg (P.weylGroupToPerm w) he'))
  intro he'
  apply hm
  apply P.root.injective
  rw [he', ← P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self,
    smul_neg, P.weylGroup_apply_root, P.root_reflectionPerm, P.reflection_apply_self]

theorem diagram_height (D : Diagram b) (i : ι) : b.height (D.root i) = b.height i := by
  apply b.induction_reflect i (p := fun j => b.height (D.root j) = b.height j)
  · intro j hj
    rw [← D.reflect, root_reflect_height, root_reflect_height, D.pairing, hj]
  · intro j hj
    rw [Base.height_one_of_mem_support ((D.support j).mp hj), Base.height_one_of_mem_support hj]
  · intro j k hj hk
    rw [← D.reflect, root_reflect_height, root_reflect_height, D.pairing, hj,
      Base.height_one_of_mem_support ((D.support k).mp hk), Base.height_one_of_mem_support hk]

theorem diagram_fix (D : Diagram b) (h : ∀ i : b.support, D.root i = i) (i : ι) :
    D.root i = i := by
  apply b.induction_reflect i (p := fun j => D.root j = j)
  · intro j hj
    rw [← D.reflect, hj]
  · exact fun j hj => h ⟨j, hj⟩
  · intro j k hj hk
    rw [← D.reflect, hj, h ⟨k, hk⟩]

theorem diagram_order_two (D : Diagram b) (h : ∀ i, D.base (D.base i) = i) (i : ι) :
    D.root (D.root i) = i := by
  have he (j : ι) : (diagramPower D 2).root j = D.root (D.root j) := by
    rw [diagramPower_root, sq, Equiv.Perm.mul_apply]
  rw [← he]
  exact diagram_fix (diagramPower D 2)
    (fun j => (he j.val).trans (congrArg Subtype.val (h j))) i

theorem diagram_order_three (D : Diagram b) (h : ∀ i, D.base (D.base (D.base i)) = i)
    (i : ι) : D.root (D.root (D.root i)) = i := by
  have he (j : ι) : (diagramPower D 3).root j = D.root (D.root (D.root j)) := by
    rw [diagramPower_root, pow_succ', sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rw [← he]
  exact diagram_fix (diagramPower D 3)
    (fun j => (he j.val).trans (congrArg Subtype.val (h j))) i

end GI.Geck.Bruhat

end
