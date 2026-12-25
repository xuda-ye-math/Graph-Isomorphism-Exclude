module

public import GIReduce.LogSquared.Positions.TreeCutInput

@[expose] public section

/-!
# Regular actions of individual listed factors and the solvable joint kernel
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Service
variable {K I S : Type} [Group K] [Group S] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (f : K →* ((∀ i, T i) × S))

def projection (i : I) : K →* T i :=
  (Pi.evalMonoidHom T i).comp ((MonoidHom.fst _ _).comp f)

def read (i : I) : RightAction K (T i) where
  act x g := x * projection f i g
  act_one x := by rw [map_one,mul_one]
  act_mul x g h := by rw [map_mul,mul_assoc]

omit [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] in
theorem read_ker (i : I) : (read f i).toPerm.ker = (projection f i).ker := by
  ext g
  rw [RightAction.ker_iff_fixed,MonoidHom.mem_ker]
  constructor
  · intro h
    have he : 1 * projection f i g = 1 := h 1
    rwa [one_mul] at he
  intro h x
  change x * projection f i g = x
  rw [h,mul_one]

def factorProbe (i : I) : Probe K where
  Y := T i
  view := read f i
  cap := Fintype.card (T i)
  small := by
    rw [read_ker,Subgroup.index_ker,← Nat.card_eq_fintype_card]
    exact Subgroup.card_le_card_group _

theorem joint_mem (l : List I) (g : K) :
    g ∈ joint (l.map (factorProbe f)) ↔ ∀ i ∈ l, (f g).1 i = 1 := by
  induction l with
  | nil => simp [joint]
  | cons i l ih =>
    rw [List.map_cons,joint,Subgroup.mem_inf,ih,List.forall_mem_cons]
    change (g ∈ (read f i).toPerm.ker ∧ _) ↔ _
    rw [read_ker]
    rfl

variable (l : List I) (hl : ∀ i, i ∈ l)

include hl in
theorem joint_solvable [Group.IsSolvable S] (h : Group.IsSolvable f.ker) :
    Group.IsSolvable (joint (l.map (factorProbe f))) := by
  let J := joint (l.map (factorProbe f))
  have le : f.ker ≤ J := by
    intro g hg
    apply (joint_mem f l g).mpr
    rw [MonoidHom.mem_ker.mp hg]
    exact fun _ _ => rfl
  apply Group.isSolvable_of_ker_le_range (Subgroup.inclusion le)
    ((MonoidHom.snd _ _).comp (f.comp J.subtype))
  intro x hx
  have h1 : f x.val = 1 := Prod.ext
    (funext fun i => (joint_mem f l x.val).mp x.property i (hl i)) hx
  exact ⟨⟨_,MonoidHom.mem_ker.mpr h1⟩,rfl⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

