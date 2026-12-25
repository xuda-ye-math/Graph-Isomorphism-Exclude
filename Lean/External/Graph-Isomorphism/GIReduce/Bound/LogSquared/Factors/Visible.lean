module

public import GIReduce.Bound.LogSquared.Factors.Trace
public import GIReduce.Bound.LogSquared.Wide.SplitTable

@[expose] public section

/-!
# Enumerating the factors visible on one child orbit

A factor acts trivially exactly when each of its generators acts
trivially. The surviving indices are invariant under the stabilizer.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Factors
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tables
open GI.Faithful.Ordinary.Table.Local
variable {d w u N t s : ℕ} {j : Internal d} {c : Rules} {F : Frame j}
    {G : Type} [Group G] {R : Numbered d s G} (S : Split R)
open GI.Tables.Fixed GI.Vector.Homogeneous.Terminal
variable {H : Type} [Group H] {n k : ℕ} {τ : RightAction H (Fin k)}
    (D : Scope R H) (ρ : RightAction H (Fin n))

variable (P : Star.Flags.Parts τ)

def live : List (Fin k) :=
  (List.finRange k).filter fun i => decide (((P.gens i).all fun g => decide (ρ.toPerm g = 1)) ≠ true)

theorem visible (i : Fin k) :
    i ∈ live ρ P ↔ ¬ listGroup (P.gens i) ≤ ρ.toPerm.ker := by
  simp only [live,List.mem_filter,List.mem_finRange,true_and,ne_eq,
    List.all_eq_true,decide_eq_true_eq,listGroup,Subgroup.closure_le,Set.subset_def,
    Set.mem_ofPred_eq,SetLike.mem_coe,MonoidHom.mem_ker]

theorem moves {i : Fin k} (hi : i ∈ live ρ P) (g : H) : τ.act i g ∈ live ρ P := by
  rw [visible] at hi ⊢
  intro h
  apply hi
  intro z hz
  have h₁ := MonoidHom.mem_ker.mp (h (P.permuted i g z hz))
  rw [map_mul,map_mul,map_inv,mul_assoc,inv_mul_eq_one] at h₁
  exact MonoidHom.mem_ker.mpr (mul_right_cancel (h₁.symm.trans (one_mul _).symm))

abbrev Index := Fin (live ρ P).length

def name (i : Index ρ P) := (live ρ P).get i

theorem injective : Function.Injective (name ρ P) :=
  (List.nodup_finRange _ |>.filter _).injective_get

theorem member (i : Index ρ P) : name ρ P i ∈ live ρ P :=
  (live ρ P).get_mem _

def action : RightAction H (Index ρ P) where
  act i g := ⟨_,List.idxOf_lt_length_of_mem (moves ρ P (member ρ P i) g)⟩
  act_one i := injective ρ P ((List.idxOf_get _).trans (τ.act_one _))
  act_mul i g h := by
    apply injective ρ P
    unfold name
    simp only [List.idxOf_get,RightAction.act_mul]

theorem equivariant (i : Index ρ P) (g : H) :
    name ρ P ((action ρ P).act i g) = τ.act (name ρ P i) g :=
  List.idxOf_get _

end GI.LogSquared.Wide.Factors
end
