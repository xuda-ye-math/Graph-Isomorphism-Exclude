module

public import GITheory.LogSquared.Classical.Restrict

@[expose] public section

/-!
# Lifting the smaller orbit

A left representative accounts for the covector. Pull the translation
back across this representative before evaluating the prime-field
coordinate. Its kernel fixes every vector of the child space.
-/

namespace GI.LogSquared.Classical.Natural.Pair
open Matrix Module Multiplicative

variable {F ι V K : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    [Field K] [AddCommGroup V] [Module K V]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (P : Pair (Unit ⊕ ι) F K V) {l : Dual (ZMod p) F}

theorem residual (hl : l 1 = 1) (v : Unit ⊕ ι → F) (y : P.nextSpace l) :
    act P.translation v y.val =
      act P.translation (coordinate l v • (fun _ => 1)) y.val := by
  let w : Unit ⊕ ι → F := coordinate l v • (fun _ => 1)
  have h : coordinate l (v-w) = 0 := by
    rw [map_sub,show coordinate l w = coordinate l v from by
      unfold w
      rw [map_smul,coordinate_one hl,smul_eq_mul,mul_one],sub_self]
  have he := y.property.1 _ h
  calc
    _ = act P.translation (w + (v-w)) y.val := by rw [add_sub_cancel]
    _ = _ := by rw [add,he]

variable [Fintype F] [Nonempty ι]

theorem lift (hl : l 1 = 1) {x : P.nextSpace l} {n : ℕ}
    (h : Covered ((P.child l).images x) n) :
    Covered (P.images x.val) ((p*(Nat.card F^Fintype.card (Unit ⊕ ι)-1))*n) := by
  classical
  obtain ⟨r,hr⟩ := transversal (F := F) (ι := ι)
  let D := ZMod p × {v : Unit ⊕ ι → F // v ≠ 0}
  have he : Fintype.card D = p*(Nat.card F^Fintype.card (Unit ⊕ ι)-1) := by
    unfold D
    rw [Fintype.card_prod,ZMod.card,Fintype.card_subtype_compl (fun v => v = 0),
      Fintype.card_subtype_eq,Fintype.card_fun,Nat.card_eq_fintype_card]
  rw [← he]
  apply h.branch (fun (d : D) y => P.linear (r d.2)
    (act P.translation (d.1 • (fun _ => 1)) y.val))
  rintro ⟨v,a⟩
  obtain ⟨i,w,b,rfl⟩ := hr a
  let u := (r i)⁻¹ • v
  have hu : r i • u = v := smul_inv_smul _ _
  refine ⟨(coordinate l u,i),(w,b),?_⟩
  change act P.translation v (P.linear (r i * block w b) x.val) =
    P.linear (r i) (act P.translation (coordinate l u • (fun _ => 1))
      ((P.child l).images x (w,b)).val)
  rw [← P.residual hl,child_image,map_mul,mul_apply_eq_comp]
  have ht := DFunLike.congr_fun (P.transport (r i) u) (P.linear (block w b) x.val)
  rw [hu] at ht
  exact ht

end GI.LogSquared.Classical.Natural.Pair
