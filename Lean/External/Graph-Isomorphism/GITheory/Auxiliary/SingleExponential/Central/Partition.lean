module

public import GITheory.Auxiliary.SingleExponential.Central.Parallel
public import GITheory.Auxiliary.SingleExponential.Central.Prescription

@[expose] public section

/-!
# Restricting prescriptions to their label orbits

The coefficient spaces may differ between labels. Grouping them by
orbit preserves the actual coordinates and the source and destination
of each semilinear block.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable {Q : Type} {P : Prescription F G I}

structure Partition (P : Prescription F G I) (Q : Type) where
  index : I → Q
  fixed : ∀ i g, index (P.ρ.act i g) = index i
  seed : Q → I
  entry : ∀ q, index (seed q) = q
  reach : ∀ i, ∃ g, P.ρ.act (seed (index i)) g = i

namespace Partition

variable (R : P.Partition Q)

abbrev Label (q : Q) := {i : I // R.index i = q}

def base (q : Q) : R.Label q := ⟨R.seed q,R.entry q⟩

def action (q : Q) : RightAction G (R.Label q) where
  act i g := ⟨P.ρ.act i.val g,(R.fixed _ _).trans i.property⟩
  act_one i := Subtype.ext (P.ρ.act_one i.val)
  act_mul i g h := Subtype.ext (P.ρ.act_mul i.val g h)

def sub (q : Q) : Prescription F G (R.Label q) where
  ρ := R.action q
  K i := P.K i.val
  p i := P.p i.val
  d i := P.d i.val
  hp i := P.hp i.val
  hd i := P.hd i.val
  p_eq e := P.p_eq (congrArg Subtype.val e)
  d_eq e := P.d_eq (congrArg Subtype.val e)
  σ e := P.σ (congrArg Subtype.val e)
  δ e := P.δ (congrArg Subtype.val e)
  σ_one _ := P.σ_one _
  σ_mul a b := P.σ_mul (congrArg Subtype.val a) (congrArg Subtype.val b)
  δ_one _ := P.δ_one _
  δ_mul a b := P.δ_mul (congrArg Subtype.val a) (congrArg Subtype.val b)

theorem transitive (q : Q) (i : R.Label q) :
    ∃ g, (R.sub q).ρ.act (R.base q) g = i := by
  obtain ⟨g,hg⟩ := R.reach i.val
  rw [i.property] at hg
  exact ⟨g,Subtype.ext hg⟩

def group : P.W ≃ₗ[F] ∀ q, (R.sub q).W where
  toFun w _ i := w i.val
  invFun w i := w (R.index i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv w := by
    funext q i
    obtain ⟨i,rfl⟩ := i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem fiber {q : Q} {i j : I} {g : G} (h : P.ρ.act i g = j) (hi : R.index i = q) :
    R.index j = q := by rw [← h,R.fixed,hi]

open Encoding

variable [DecidableEq Q]

def applyAt (S : End F P.W) (q : Q) : End F (R.sub q).W :=
  piece ((R.group.toLinearMap.comp S).comp R.group.symm.toLinearMap) q

theorem applyAt_eq (S : End F P.W) (q : Q) (w : (R.sub q).W) (i : R.Label q) :
    R.applyAt S q w i = S (R.group.symm (Pi.single q w)) i.val := rfl

theorem recover {g : G} {S : End F P.W} (hs : P.Allowed g S) (q : Q) :
    (R.sub q).Allowed g (R.applyAt S q) := by
  intro i j e
  have he : P.ρ.act i.val g = j.val := congrArg Subtype.val e
  obtain ⟨A,hA⟩ := hs _ _ he
  refine ⟨A,fun w => ?_⟩
  have h : R.group.symm (Pi.single q w) i.val = w i := by
    change R.group (R.group.symm (Pi.single q w)) q i = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same]
  rw [R.applyAt_eq,hA,h]
  rfl

theorem original {g : G} {S : End F P.W} (hs : P.Allowed g S) :
    S = collect R.group (R.applyAt S) := by
  apply LinearMap.ext
  intro w
  apply R.group.injective
  funext q j
  let i := (R.action q).act j g⁻¹
  have he : P.ρ.act i.val g = j.val := P.ρ.inv_act _ _
  obtain ⟨A,hA⟩ := hs _ _ he
  have h : R.group.symm (Pi.single q (R.group w q)) i.val = w i.val := by
    change R.group (R.group.symm (Pi.single q (R.group w q))) q i = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same]
    rfl
  rw [collect_apply,R.applyAt_eq,hA,h]
  exact hA w

theorem criterion (g : G) (S : End F P.W) :
    P.Allowed g S ↔ ∃ B, (∀ q, (R.sub q).Allowed g (B q)) ∧ S = collect R.group B := by
  constructor
  · exact fun h => ⟨_,R.recover h,R.original h⟩
  rintro ⟨B,h,rfl⟩ i j e
  let q := R.index i
  let a : R.Label q := ⟨i,rfl⟩
  let b : R.Label q := ⟨j,R.fiber e rfl⟩
  have he : (R.sub q).ρ.act a g = b := Subtype.ext e
  obtain ⟨A,hA⟩ := h q a b he
  refine ⟨A,fun w => ?_⟩
  exact (congrFun (collect_apply R.group B w q) b).trans (hA (R.group w q))

end Partition

end Prescription
end GI.Auxiliary.SingleExponential.Central
