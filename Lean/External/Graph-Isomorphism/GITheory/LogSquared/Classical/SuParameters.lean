module

public import GITheory.LogSquared.Classical.SuRows
public import GITheory.LogSquared.Classical.OrthogonalStep

@[expose] public section

/-!
# Transporting the unitary parameters back to the original matrices
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

variable [Finite F] (d : Model F q)

def embed : StatedSU n q F →* StatedSU (n+2) q F :=
  (transport d).comp (smaller d)

def parameters : Parameters (embed (n := n) d) (Col n F) (traceZero F) where
  center := (transport d).comp central
  row x := transport d (row d x)
  c := pairing n d.k
  shift := action
  test := ofAdd (test d.z)
  hit := detect d.trace d.z
  commute x t := by rw [MonoidHom.comp_apply,← map_mul,row_commute, map_mul]
  multiply x y := by rw [MonoidHom.comp_apply,← map_mul,row_mul,map_mul]
  central g t := by
    rw [embed,MonoidHom.comp_apply,MonoidHom.comp_apply,← map_mul,block_central,map_mul]
  transport g x := by
    rw [embed,MonoidHom.comp_apply,← map_mul,block_row,map_mul]
    rfl

theorem test_image :
    QuotientGroup.mk' ((StatedScalars _ F).subgroupOf (StatedSU (n+2) q F))
      ((parameters d).center (parameters (n := n) d).test) ≠ 1 := by
  apply nonscalar_image
  rintro ⟨a,ha⟩
  have h := ha (chart d n (1,0,0))
  change act (lift d (central (ofAdd (test d.z)))) (chart d n (1,0,0)) = _ at h
  rw [lift_apply,← map_smul] at h
  have he := (chart d n).injective h
  dsimp [central] at he
  rw [shift_at_one] at he
  have hz := congrArg (fun v => v.2.2) he
  apply d.moved
  exact (sub_eq_zero.mp (by simpa [test] using hz : d.z - star d.z = 0)).symm

def inside : Col n F →+ Col (n+2) F where
  toFun x := chart d n (0,x,0)
  map_zero' := map_zero (chart d n)
  map_add' x y := by rw [← map_add]; simp

theorem block_action (g : StatedSU n q F) (v : V (Fin n) F) :
    act (embed d g) (chart d n v) = chart d n (v.1,act g v.2.1,v.2.2) :=
  lift_apply d (smaller d g) v

theorem inclusion :
    Inclusion (pairing n d.k) (pairing (n+2) d.k) action action (embed d) (inside d) := by
  constructor
  · intro x y
    apply Subtype.ext
    simp [inside,pairing,correction,chart_form,form]
  · intro g x
    exact block_action d g (0,x,0)
  intro y
  obtain ⟨⟨a,u,b⟩,rfl⟩ := (chart d n).surjective y
  refine ⟨u,chart d n (a,0,b),?_,?_,?_⟩
  · change _ = chart d n (0,u,0) + _
    rw [← map_add]
    simp
  · intro g
    change act (embed d g) _ = _
    rw [block_action,map_zero]
  intro x
  constructor <;> apply Subtype.ext <;> simp [inside,pairing,correction,chart_form,form]

end
end GI.LogSquared.Classical.Twist.Data.Unitary
