module

public import GITheory.Group.Sift.Pointwise

@[expose] public section

/-!
# Recovering a transporter on a prefix

Given the desired action of an ambient element on the first points of
a base, strip its transversal representatives. Their product belongs
to the generated group. It agrees with the target on the entire prefix
whenever any group element does. This includes the case of a projection
kernel, where the target need not itself belong to the generated group.
-/

namespace GI.Sift

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X] (ρ : RightAction G X)
  {s : List G} {g h : G}

/-- Sift only through the chosen prefix of the tentative list. -/
def strip : List X → List G → G → G
  | [], _, g => g
  | x :: xs, s, g => strip xs (fixing ρ x s) (residual ρ x (orbitReps ρ x s) g)

/-- The product of the removed representatives is in the group, including
on unsuccessful searches. -/
theorem strip_product (points : List X) (s : List G) (g : G) :
    (strip ρ points s g)⁻¹ * g ∈ listGroup s := by
  induction points generalizing s g with
  | nil => simp [strip]
  | cons x points ih =>
    have h := ((fixing_le ρ x s) (ih (fixing ρ x s) (residual ρ x (orbitReps ρ x s) g))).1
    rw [strip]
    have he := (listGroup s).mul_mem h (representative_inside ρ x s g)
    rw [mul_assoc, residual, inv_mul_cancel_right] at he
    exact he

/-- Equal images at the queried points select the same representatives
at every visited level. -/
theorem strip_congr (points all : List X) (s : List G) (hsub : points ⊆ all)
    (he : ∀ x ∈ all, ρ.act x g = ρ.act x h) :
    ∀ x ∈ all, ρ.act x (strip ρ points s g) = ρ.act x (strip ρ points s h) := by
  induction points generalizing s g h with
  | nil => exact he
  | cons y ys ih =>
    rw [strip, strip]
    apply ih _ (fun _ h => hsub (List.mem_cons_of_mem _ h))
    intro x hx
    have hrep := representative_congr ρ y (orbitReps ρ y s) (he y (hsub List.mem_cons_self))
    rw [residual, residual, ρ.act_mul, ρ.act_mul, he x hx, hrep]

/-- If the input is already in the subgroup, the residual lies in the
pointwise stabilizer of the prefix. -/
theorem strip_inside (points rest : List X) (hb : IsBase ρ (points ++ rest) (listGroup s))
    (hd : repair ρ (points ++ rest) s = none) (hg : g ∈ listGroup s) :
    strip ρ points s g ∈ listGroup (fixMany ρ points s) := by
  induction points generalizing s g with
  | nil => exact hg
  | cons x points ih =>
    rw [List.cons_append] at hb hd
    obtain ⟨heq, hd'⟩ := repair_done_cons ρ hb hd
    rw [strip, fixMany]
    apply ih (hb.tail.mono (fixing_le _ _ _)) hd'
    rw [heq]
    exact residual_inside ρ x s hg

/-- A candidate element whose projected action can be checked directly. -/
def recover (points rest : List X) (s : List G) (g : G) : G :=
  (strip ρ points (strongList ρ (points ++ rest) s) g)⁻¹ * g

theorem recover_mem (points rest : List X) (hb : IsBase ρ (points ++ rest) (listGroup s))
    (g : G) : recover ρ points rest s g ∈ listGroup s := by
  have heq := (strongList_correct ρ hb).1
  exact heq ▸ strip_product ρ points (strongList ρ (points ++ rest) s) g

theorem recover_agrees (points rest : List X) (hb : IsBase ρ (points ++ rest) (listGroup s))
    (hh : h ∈ listGroup s) (he : ∀ x ∈ points, ρ.act x g = ρ.act x h) :
    ∀ x ∈ points, ρ.act x (recover ρ points rest s g) = ρ.act x g := by
  let t := strongList ρ (points ++ rest) s
  have heq : listGroup t = listGroup s := (strongList_correct ρ hb).1
  have hb' : IsBase ρ (points ++ rest) (listGroup t) := heq.symm ▸ hb
  have hd : repair ρ (points ++ rest) t = none := rebuild_done ρ _ hb (by omega)
  have hh' := strip_inside ρ points rest hb' hd (heq.symm ▸ hh : h ∈ listGroup t)
  have hf := ((fixMany_correct ρ points rest hb' hd _).mp hh').2
  intro x hx
  have hfix := (strip_congr ρ points points t (fun _ h => h) he x hx).trans (hf x hx)
  rw [recover, ρ.act_mul, (ρ.act_eq_iff _ _ _).mp hfix]

/-- Testing the computed candidate is an exact decision procedure. -/
theorem recover_iff (points rest : List X) (hb : IsBase ρ (points ++ rest) (listGroup s))
    (g : G) :
    (∀ x ∈ points, ρ.act x (recover ρ points rest s g) = ρ.act x g) ↔
      ∃ h ∈ listGroup s, ∀ x ∈ points, ρ.act x g = ρ.act x h := by
  constructor
  · exact fun h => ⟨_, recover_mem ρ points rest hb g, fun x hx => (h x hx).symm⟩
  · rintro ⟨h, hh, he⟩
    exact recover_agrees ρ points rest hb hh he

end GI.Sift
