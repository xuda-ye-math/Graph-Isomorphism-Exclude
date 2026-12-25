module

public import GITheory.Auxiliary.SingleExponential.Central.Encoding
public import GITheory.Auxiliary.SingleExponential.Central.Comparison

@[expose] public section

/-!
# A rule on a permutation basis

The argument action permutes the basis rather than the ambient matrices.
Reading the columns recovers the individual intertwining equations for
arbitrary endomorphisms, including the singular ones.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Encoding

open Module GI.Position.Batches MulOpposite

variable {F G Ω W U : Type} [Field F] [Group G] [AddCommGroup W] [Module F W]
    [AddCommGroup U] [Module F U]

open GI.FiniteAlgebra GI.Auxiliary.Residue

variable (ρ : RightAction G Ω) (ops : Ω → End F U)

def permutation (F : Type) [Field F] : LinearRight F G (Ω → F) where
  act g :=
    { toFun := fun x i => x (ρ.act i g⁻¹)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_one x := funext fun i => by simp
  act_mul g h x := funext fun i => by simp [ρ.act_mul]

theorem permutation_single [DecidableEq Ω] (g : G) (l : Ω) :
    (permutation ρ F).act g (Pi.single l 1) = Pi.single (ρ.act l g) 1 := by
  funext i
  have he : ρ.act i g⁻¹ = l ↔ i = ρ.act l g := by
    rw [ρ.act_eq_iff,inv_inv,eq_comm]
  simp [permutation,Pi.single_apply,he]

variable [Fintype Ω]

def column : (Ω → F) →ₗ[F] RowEnd F U where
  toFun x := ∑ i, x i • op (ops i)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

theorem single [DecidableEq Ω] (l : Ω) :
    column ops (Pi.single l 1) = op (ops l) := by
  simp [column,Pi.single_apply]

def rule : Rule F G (Ω → F) (RowEnd F U) (RowEnd F U) where
  action := permutation ρ F
  left := column ops
  right := column ops

theorem unital (l : Ω) (hl : ops l = 1) (he : ∀ g, ρ.act l g = l) :
    (rule ρ ops).Unital := by
  classical
  refine ⟨Pi.single l 1,?_,?_,?_⟩
  · rw [rule,single,hl]; rfl
  · rw [rule,single,hl]; rfl
  intro g
  rw [rule,permutation_single,he]

theorem all (g : G) (V : RowEnd F U) :
    (∀ d, (rule ρ ops).left d * V = V * (rule ρ ops).right ((rule ρ ops).action.act g d)) ↔
      Intertwines ρ ops g V.unop := by
  classical
  change (∀ d, column ops d * V = V * column ops ((permutation ρ F).act g d)) ↔ _
  constructor
  · intro h l u
    have e := h (Pi.single l 1)
    rw [permutation_single,single,single] at e
    exact congrArg (fun Z : RowEnd F U => Z.unop u) e
  intro h d
  have he : d = ∑ i, d i • Pi.single i 1 := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,map_sum,map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smul,map_smul,permutation_single,single,single,smul_mul_assoc,mul_smul_comm]
  exact congrArg (d i • ·) (row_ext (a := op (ops i) * V) (b := V * op (ops (ρ.act i g))) (h i))

theorem valid (g : G) (V : (RowEnd F U)ˣ) :
    Comparison.Valid (rule ρ ops) g V ↔ Intertwines ρ ops g V.val.unop :=
  all ρ ops g _

namespace Exact

variable {ρ : RightAction G Ω} {ops : Ω → End F U} {ι : W →ₗ[F] U}
    {allow : G → End F W → Prop}

variable (h : Exact ρ ops ι allow)

include h

theorem singular_iff (g : G) (S : End F W) :
    allow g S ↔ ∃ V : RowEnd F U,
      (∀ d, (rule ρ ops).left d * V = V * (rule ρ ops).right ((rule ρ ops).action.act g d)) ∧
        ∀ w, V.unop (ι w) = ι (S w) := by
  constructor
  · intro hs
    obtain ⟨V,hv,he⟩ := h.extend hs
    exact ⟨op V,(all _ _ _ _).mpr hv,he⟩
  rintro ⟨V,hv,he⟩
  exact h.induced ((all _ _ _ _).mp hv) he

theorem unit_iff [Finite G] [Finite W] (g : G) (S : (RowEnd F W)ˣ) :
    allow g S.val.unop ↔ ∃ V : (RowEnd F U)ˣ, Comparison.Valid (rule ρ ops) g V ∧
        ∀ w, V.val.unop (ι w) = ι (S.val.unop w) := by
  constructor
  · intro hs
    obtain ⟨V,hv,he⟩ := h.extend hs
    obtain ⟨a,ha⟩ := h.unit hv he
    refine ⟨a,(valid _ _ _ _).mpr ?_,?_⟩
    · rw [ha]; exact hv
    rw [ha]
    exact he
  rintro ⟨V,hv,he⟩
  exact h.induced ((valid _ _ _ _).mp hv) he

theorem restrict_unit [Finite U] {g : G} {V : (RowEnd F U)ˣ}
    (hv : Comparison.Valid (rule ρ ops) g V) :
    ∃ S : (RowEnd F W)ˣ, allow g S.val.unop ∧ ∀ w, V.val.unop (ι w) = ι (S.val.unop w) := by
  obtain ⟨S,hs,he⟩ := h.restrict ((valid _ _ _ _).mp hv)
  obtain ⟨a,ha⟩ := h.unit_induced he
  refine ⟨a,?_⟩
  rw [ha]
  exact ⟨hs,he⟩

end Exact

end GI.Auxiliary.SingleExponential.Central.Encoding
