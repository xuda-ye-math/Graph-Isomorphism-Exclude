module

public import GIReduce.LogSquared.Positions.TreePassiveProjection

@[expose] public section

/-!
# Successive kernel lists for the active labels outside a batch
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I X Y : Type} [Group S] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (ρ : RightAction S Y) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module

open GI.Service
variable [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (D : Service.Domain S X) (s : List S) (hs : listGroup s = ⊤)

def translation (i : I) : RightAction S (T i) where
  act x g := x * f i g
  act_one x := by rw [map_one,mul_one]
  act_mul x g k := by rw [map_mul,mul_assoc]

omit [DecidableEq S] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem translation_kernel (i : I) : (translation f i).toPerm.ker = (f i).ker := by
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro hg
    have he := (translation f i).inv_toPerm_apply g 1
    rw [hg,inv_one] at he
    exact (one_mul (f i g)).symm.trans he.symm
  · intro hg
    apply inv_eq_one.mp
    ext x
    rw [RightAction.inv_toPerm_apply]
    exact (congrArg (fun z => x*z) hg).trans (mul_one _)

def freeze : List I → List S
  | [] => silent D ρ Finset.univ.toList s
  | i :: l => D.reduce (D.ρ.kernelList (translation f i) D.points
      Finset.univ.toList (freeze l))

include hs in
theorem freeze_iff (l : List I) (g : S) :
    g ∈ listGroup (freeze ρ f D s l) ↔ ρ.toPerm g = 1 ∧ ∀ i ∈ l, f i g = 1 := by
  induction l with
  | nil =>
    rw [freeze,silent_eq D ρ _ (by simp) s hs]
    simp [MonoidHom.mem_ker]
  | cons i l ih =>
    rw [freeze,D.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ (by simp)
      (D.ρ.sum_base_of_faithful _ _ _ D.covers D.faithful _),translation_kernel,mem_inf,ih,
      MonoidHom.mem_ker]
    simp only [List.forall_mem_cons]
    tauto

theorem freeze_length (l : List I) : (freeze ρ f D s l).length ≤ Fintype.card X^2 := by
  cases l <;> rw [freeze] <;> exact D.reduce_bound _

end Passive

end Mixed
end GI.LogSquared.Positions
end

