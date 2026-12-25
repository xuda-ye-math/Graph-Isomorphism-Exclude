module

public import GITheory.Group.Height.Outer.Geck.Positive.Orbits

@[expose] public section

/-!
# Permutations on the diagram orbit set

Functions commuting with a diagram permutation descend to the finite
set of cycles. Height, sign and negation are independent of the chosen
representative of each cycle.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Finite ι] {b : P.Base} (D : Diagram b)

theorem orb_map_congr {f : ι → ι} (hf : ∀ i, f (D.root i) = D.root (f i))
    {i j : ι} (h : orb D i = orb D j) : orb D (f i) = orb D (f j) := by
  obtain ⟨n,rfl⟩ := (mem_orbit_iff D j i).mp ((orb_eq_iff D j i).mp h)
  apply (orb_eq_iff D _ _).mpr
  apply (mem_orbit_iff D _ _).mpr
  refine ⟨n,?_⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,hf]

theorem orb_map_rep {f : ι → ι} (hf : ∀ i, f (D.root i) = D.root (f i)) (i : ι) :
    orb D (f (orb D i).rep) = orb D (f i) :=
  orb_map_congr D hf (orb_rep (orb D i))

theorem orb_neg_rep (i : ι) :
    orb D (P.reflectionPerm (orb D i).rep (orb D i).rep) = orb D (P.reflectionPerm i i) :=
  orb_map_rep D (f := fun k => P.reflectionPerm k k) (fun k => D.reflect k k) i

variable [P.IsReduced]

theorem orb_rep_height (i : ι) : b.height (orb D i).rep = b.height i := by
  obtain ⟨n,he⟩ := (mem_orbit_iff D i (orb D i).rep).mp (orb D i).rep_mem
  rw [← he,← diagramPower_root,diagram_height]

theorem orb_pos_rep (i : ι) : b.IsPos (orb D i).rep ↔ b.IsPos i := by
  change 0 < b.height (orb D i).rep ↔ 0 < b.height i
  rw [orb_rep_height]

end GI.Geck.Bruhat
end
