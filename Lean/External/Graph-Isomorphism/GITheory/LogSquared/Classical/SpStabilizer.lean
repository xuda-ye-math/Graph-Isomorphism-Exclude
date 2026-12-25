module

public import GITheory.LogSquared.Classical.SpBlock

@[expose] public section

/-!
# The pointwise stabilizer of the initial pair
-/

namespace GI.LogSquared.Classical.Twist.Data.Symplectic
open CFSG.Open Matrix
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] {n : ℕ}

def start (n : ℕ) (F : Type) [Field F] : Plane n F := (1,0,0)
def finish (n : ℕ) (F : Type) [Field F] : Plane n F := (0,0,1)

variable {g : StatedSp (n+1) F}
    (he : planeAct g (start n F) = start n F)
    (hf : planeAct g (finish n F) = finish n F)

def middle (g : StatedSp (n+1) F) : Col n F →ₗ[F] Col n F where
  toFun v := (planeAct g (0,v,0)).2.1
  map_add' v w := by
    have h := map_add (planeAct g) ((0,v,0) : Plane n F) (0,w,0)
    simpa using congrArg (fun z => z.2.1) h
  map_smul' a v := by
    have h := map_smul (planeAct g) a ((0,v,0) : Plane n F)
    simpa using congrArg (fun z => z.2.1) h

include he hf

theorem preserved (x : Col n F) : planeAct g (0,x,0) = (0,middle g x,0) := by
  have l := planeAct_inv g (0,x,0) (finish n F)
  have r := planeAct_inv g (start n F) (0,x,0)
  rw [hf] at l
  rw [he] at r
  apply Prod.ext
  · simpa [Alternating.plane,finish] using l
  exact Prod.ext rfl (by simpa [Alternating.plane,start] using r)

theorem acts_block (x : Plane n F) :
    planeAct g x = (x.1,middle g x.2.1,x.2.2) := by
  have h : x = x.1 • start n F + (0,x.2.1,0) + x.2.2 • finish n F := by
    simp [start,finish]
  conv_lhs => rw [h]
  rw [map_add,map_add,map_smul,map_smul,he,hf,preserved he hf]
  simp [start,finish]

theorem stabilizer [Finite F] : ∃ l : StatedSp n F, embed l = g := by
  have hin : Function.Injective (middle g) := by
    intro x y h
    have q : planeAct g (0,x,0) = planeAct g (0,y,0) := by
      rw [preserved he hf,preserved he hf,h]
    exact congrArg (fun z => z.2.1) ((planeAct g).injective q)
  let m := LinearEquiv.ofBijective (middle g) ⟨hin,Finite.surjective_of_injective hin⟩
  have inv : ∀ x y, bracket (m x) (m y) = bracket x y := by
    intro x y
    have h := planeAct_inv g (0,x,0) (0,y,0)
    rw [preserved he hf,preserved he hf] at h
    simp only [Alternating.plane,zero_mul,sub_zero,zero_add] at h
    exact h
  refine ⟨realize m inv,motion_injective ?_⟩
  ext1 x
  change planeAct (embed _) x = planeAct g x
  rw [planeAct_embed,act_realize,acts_block he hf]
  rfl

omit he hf in
theorem block_iff [Finite F] :
    (∃ l : StatedSp n F, embed l = g) ↔
      planeAct g (start n F) = start n F ∧ planeAct g (finish n F) = finish n F := by
  constructor
  · rintro ⟨l,rfl⟩
    simp [planeAct_embed,start,finish]
  rintro ⟨h,k⟩
  exact stabilizer h k

end
end GI.LogSquared.Classical.Twist.Data.Symplectic
