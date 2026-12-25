module

public import GITheory.Vector.Homogeneous.Split.Copies
public import GITheory.Abelian.Types.Table
public import GITheory.Vector.Affine.Normal

@[expose] public section

/-!
# Passing homogeneity to one copy

The commutant on the direct power is a matrix algebra over the commutant
on one copy. A central idempotent on the latter acts by the same operator
on each copy. This proof uses explicit matrix coefficients and does not
require semisimplicity for the central-idempotent argument.
-/

noncomputable section
namespace GI.Vector.Homogeneous.Split.Model

open GI.FiniteAlgebra GI.Abelian GI.Vector.Affine GI.FiniteAlgebra.Solvable Module

variable {F G V : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    {ρ : LinearRight F G V} {K B : Subgroup G} (D : Model ρ K)

def insertCopy (j : Fin D.l) : D.U →ₗ[F] V :=
  D.e.toLinearMap.comp (LinearMap.single F (fun _ => D.U) j)

theorem pull_insertCopy (i j : Fin D.l) (x : D.U) :
    D.pull i (D.insertCopy j x) = if i = j then x else 0 := by
  change D.pull i (D.e (Pi.single j x)) = _
  rw [D.pull_e,Pi.single_apply]

theorem insertCopy_act (j : Fin D.l) (k : K) (x : D.U) :
    D.insertCopy j (D.action.act k x) = ρ.act k.val (D.insertCopy j x) := by
  apply D.pull_ext
  intro i
  rw [D.pull_insertCopy,D.pull_act,D.pull_insertCopy]
  split <;> simp

theorem sum_insertCopy (x : V) : ∑ j, D.insertCopy j (D.pull j x) = x := by
  change ∑ j, D.e (Pi.single j (D.e.symm x j)) = x
  rw [← map_sum,LinearMap.sum_single_apply,D.e.apply_symm_apply]

def together (a : End F D.U) : End F V :=
  D.e.toLinearMap.comp (LinearMap.pi (fun j => a.comp (D.pull j)))

theorem pull_together (a : End F D.U) (j : Fin D.l) (x : V) :
    D.pull j (D.together a x) = a (D.pull j x) :=
  D.pull_e j (fun r => a (D.pull r x))

theorem together_insertCopy (a : End F D.U) (j : Fin D.l) (x : D.U) :
    D.together a (D.insertCopy j x) = D.insertCopy j (a x) := by
  apply D.pull_ext
  intro i
  rw [D.pull_together,D.pull_insertCopy,D.pull_insertCopy]
  split <;> simp

def togetherMap (h : B ≤ K) (a : D.action.intertwiners (B.subgroupOf K)) :
    ρ.intertwiners B := by
  refine ⟨D.together a.val,(ρ.intertwines_iff _ _).mpr ?_⟩
  intro g hg
  let k : K := ⟨g,h hg⟩
  apply LinearMap.ext
  intro x
  apply D.pull_ext
  intro i
  change D.pull i (ρ.act k.val (D.together a.val x)) =
    D.pull i (D.together a.val (ρ.act k.val x))
  rw [D.pull_act,D.pull_together,D.pull_together,D.pull_act]
  exact DFunLike.congr_fun ((D.action.intertwines_iff _ _).mp a.property k hg) _

def entry (T : ρ.intertwiners B) (i j : Fin D.l) :
    D.action.intertwiners (B.subgroupOf K) := by
  refine ⟨(D.pull i).comp (T.val.comp (D.insertCopy j)),
    (D.action.intertwines_iff _ _).mpr ?_⟩
  intro k hk
  apply LinearMap.ext
  intro x
  simp only [mul_apply_eq_comp,LinearMap.comp_apply,← D.pull_act,D.insertCopy_act]
  exact congrArg (D.pull i)
    (DFunLike.congr_fun ((ρ.intertwines_iff _ _).mp T.property k.val hk) (D.insertCopy j x))

theorem together_idempotent (h : B ≤ K) (a : Types.Index D.action (B.subgroupOf K)) :
    IsIdempotentElem (D.togetherMap h a.val) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply D.pull_ext
  intro i
  change D.pull i (D.together a.val.val (D.together a.val.val x)) =
    D.pull i (D.together a.val.val x)
  rw [D.pull_together,D.pull_together]
  exact congrArg (fun f : D.action.intertwiners (B.subgroupOf K) => f.val (D.pull i x))
    a.property.1.eq

theorem together_central (h : B ≤ K) (a : Types.Index D.action (B.subgroupOf K))
    (T : ρ.intertwiners B) : D.togetherMap h a.val * T = T * D.togetherMap h a.val := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  rw [← D.sum_insertCopy x,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply D.pull_ext
  intro i
  change D.pull i (D.together a.val.val (T.val (D.insertCopy j (D.pull j x)))) =
    D.pull i (T.val (D.together a.val.val (D.insertCopy j (D.pull j x))))
  rw [D.pull_together,D.together_insertCopy]
  exact congrArg (fun f : D.action.intertwiners (B.subgroupOf K) => f.val (D.pull j x))
    (a.property.2.1 (D.entry T i j))

theorem together_nonzero (h : B ≤ K) (a : Types.Index D.action (B.subgroupOf K)) :
    D.togetherMap h a.val ≠ 0 := by
  intro he
  apply a.property.2.2.1
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  let i : Fin D.l := ⟨0,D.pos⟩
  have ht := congrArg (fun f : ρ.intertwiners B => D.pull i (f.val (D.diagonal x))) he
  change D.pull i (D.together a.val.val (D.diagonal x)) = D.pull i 0 at ht
  rw [D.pull_together,D.pull_diagonal,map_zero] at ht
  exact ht

variable [Finite V]

theorem unique_label_one (h1 : Subsingleton (Types.Index ρ B)) (b : Types.Index ρ B) :
    b.val = 1 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Types.separate (ρ := ρ) (H := B)
  intro c
  rw [h1.elim c b]
  exact congrArg (fun f : ρ.intertwiners B => f.val x) b.property.1.eq

theorem one_type (h : B ≤ K) (h1 : Subsingleton (Types.Index ρ B)) :
    Subsingleton (Types.Index D.action (B.subgroupOf K)) := by
  have : Nontrivial D.U := D.simple.nontrivial
  have : Nontrivial V := D.diagonal_injective.nontrivial
  obtain ⟨b⟩ := Types.nonempty ρ B
  have hb := unique_label_one h1 b
  have all_one (a : Types.Index D.action (B.subgroupOf K)) : a.val = 1 := by
    have he : D.togetherMap h a.val = 1 :=
      ((b.property.2.2.2 _ (D.together_idempotent h a) (D.together_central h a)
        (by rw [hb,mul_one])).resolve_left (D.together_nonzero h a)).trans hb
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    let i : Fin D.l := ⟨0,D.pos⟩
    have ht := congrArg (fun f : ρ.intertwiners B => D.pull i (f.val (D.diagonal x))) he
    change D.pull i (D.together a.val.val (D.diagonal x)) = D.pull i (D.diagonal x) at ht
    rw [D.pull_together,D.pull_diagonal] at ht
    exact ht
  exact ⟨fun a c => Subtype.ext ((all_one a).trans (all_one c).symm)⟩

theorem one_type_map (A : Subgroup K)
    (h1 : Subsingleton (Types.Index ρ (A.map K.subtype))) :
    Subsingleton (Types.Index D.action A) := by
  have he := D.one_type (Subgroup.map_subtype_le A) h1
  have ha : (A.map K.subtype).subgroupOf K = A := by
    ext k
    constructor
    · rintro ⟨z,hz,he⟩
      rwa [← K.subtype_injective he]
    intro hk
    exact ⟨k,hk,rfl⟩
  rwa [ha] at he

theorem isotypic {A : Subgroup K} [A.Normal]
    (h1 : Subsingleton (Types.Index D.action A)) {U W : Submodule F D.U}
    (hu : Constituent D.action A U) (hw : Constituent D.action A W) :
    ∃ T : D.action.intertwiners A, U.map T.val = W := by
  have := D.finite
  have : Nontrivial D.U := D.simple.nontrivial
  obtain ⟨a⟩ := Types.nonempty D.action A
  have top (x : D.U) : x ∈ part a := ⟨x,by rw [unique_label_one h1 a]; rfl⟩
  exact Types.isotypic (semisimple_normal D.action_simple A) a hu
    (fun x _ => top x) hw (fun x _ => top x)

end GI.Vector.Homogeneous.Split.Model
