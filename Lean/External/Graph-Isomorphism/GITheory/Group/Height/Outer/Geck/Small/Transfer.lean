module

public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitAction
public import GITheory.Group.Height.Outer.Geck.Weyl.Split

@[expose] public section

/-!
# Opposite coordinates by a longest Weyl representative

Pull an element and the torus action back to the known coordinate
chart. The root permutation relabels the coordinates, and conjugation
of the diagonal characters gives their new multipliers.
-/

noncomputable section

namespace GI.Geck.Bruhat

open RootPairing

def RootWeights.Coordinates.transfer {G I J K : Type*} [Group G] [Field K]
    {H U V : Subgroup G} {X : I → Subgroup G} {Y : J → Subgroup G}
    {w : RootWeights H X (fun _ => K)} (c : w.Coordinates U)
    (z : RootWeights H Y (fun _ => K)) (a : MulAut G) (e : I ≃ J)
    (hu : U.map a.toMonoidHom = V) (hx : ∀ i, (X i).map a.toMonoidHom = Y (e i))
    (pull : H → H) (hp : ∀ h, (pull h).val = a.symm h.val)
    (hw : ∀ i h, w.χ i (pull h) = z.χ (e i) h) : z.Coordinates V := by
  let back : V → U := fun v => ⟨a.symm v.val,Subgroup.mem_map_equiv.mp (hu.ge v.property)⟩
  refine ⟨fun v j => c.get (back v) (e.symm j),?_,?_,?_,?_⟩
  · intro v hv
    have he : back v = 1 := c.zero _ (fun i => by simpa using hv (e i))
    apply Subtype.ext
    apply a.symm.injective
    rw [Subgroup.coe_one,map_one]
    exact congrArg (fun u : U => u.val) he
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← hx i,← hu]
    exact Subgroup.map_mono (c.le i)
  · intro j v
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [← hx i,Subgroup.mem_map_equiv]
    change (back v).val ∈ X i ↔ ∀ j, j ≠ e i → c.get (back v) (e.symm j) = 0
    rw [c.line i]
    constructor
    · intro h j hj
      exact h _ (fun he => hj (e.symm_apply_eq.mp he))
    intro h j hj
    simpa using h (e j) (e.injective.ne hj)
  · intro h u v he j
    obtain ⟨i,rfl⟩ := e.surjective j
    have hb : (pull h).val * (back u).val * (pull h).val⁻¹ = (back v).val := by
      change (pull h).val * a.symm u.val * (pull h).val⁻¹ = a.symm v.val
      rw [hp,← he,map_mul,map_mul,map_inv]
    have hm := c.scale (pull h) _ _ hb i
    rw [hw] at hm
    simpa only [Equiv.symm_apply_apply] using hm

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} [Fintype ι] [P.IsReduced] {b : P.Base}

theorem rootCharacter_pull (s : Coloring b) {K : Type*} [Field K]
    (g : monomial b K) (d : diagonal b K) (i : ι) :
    rootCharacter b K i (pullDiagonal g d) =
      rootCharacter b K (P.weylGroupToPerm (weylHom b K g) i) d := by
  rw [rootCharacter,rootCharacter,MonoidHom.inv_apply,MonoidHom.inv_apply,
    diagonalCharacter_pull s,weyl_neg_root]

def splitOppositeCoordinates (s : Coloring b) (K : Type*) [Field K]
    (c : ((splitWeights s K).reindex (fun i : {i // b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).U) :
    ((splitWeights s K).reindex (fun i : {i // ¬ b.IsPos i} => i.val)).Coordinates
      (splitDatum b K).opposite := by
  let w := (exists_weyl_longest b).choose
  let n := (weylHom_surjective b K w).choose
  have hn : weylHom b K n = w := (weylHom_surjective b K w).choose_spec
  have rev : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm (weylHom b K n) i) := by
    rw [hn]
    exact (exists_weyl_longest b).choose_spec
  let e : {i // b.IsPos i} ≃ {i // ¬ b.IsPos i} :=
    (P.weylGroupToPerm (weylHom b K n)).subtypeEquiv fun i => by
      rw [weyl_sign_reversal_iff b rev,not_not]
  let D := splitDatum b K
  have he := D.forgetSimple.sign_reversing (D.laws_of_action (split_action b K)) n rev
  exact c.transfer _ (MulAut.conj n.val) e he
    (fun i => (frame b K i.val).conj_root n) (pullDiagonal n)
    (fun _ => rfl) (fun i d => rootCharacter_pull s n d i.val)

end GI.Geck.Bruhat

end
