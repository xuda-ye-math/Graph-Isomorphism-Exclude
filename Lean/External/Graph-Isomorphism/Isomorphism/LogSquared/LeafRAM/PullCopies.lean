module

public import Isomorphism.LogSquared.LeafRAM.OneCopy

@[expose] public section

/-! # Pulling a simple constituent back to the original permutation source -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

namespace GI.Vector.Source

open GI.FiniteAlgebra

variable {p : ℕ} [Fact p.Prime] {H D E V W I : Type} [Group H] [Group D] [Group E]
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
    {ρ : LinearRight (ZMod p) D V} {σ : LinearRight (ZMod p) E W}

namespace Copies

variable (C : Copies I ρ σ) (S : Origin H ρ)

/-- Pull back the projection of the supported submodule along the original
additive quotient. No splitting is chosen. -/
def preimage (s : Finset I) (i : I) : Subgroup H where
  carrier := {x | ∃ a : S.A, a.val = x ∧ ∃ v ∈ C.supported s, v i = S.project a}
  one_mem' := ⟨1,rfl,0,Submodule.zero_mem _,S.identity.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl,v,hv,he⟩ ⟨b,rfl,w,hw,hf⟩
    exact ⟨a*b,rfl,v+w,(C.supported s).add_mem hv hw,by rw [Pi.add_apply,he,hf,S.mul]⟩
  inv_mem' := by
    rintro _ ⟨a,rfl,v,hv,he⟩
    exact ⟨a⁻¹,rfl,-v,(C.supported s).neg_mem hv,by rw [Pi.neg_apply,he,S.inverse]⟩

include C S in
/-- A finite sum, a stable subspace and a simple quotient do not enlarge
the underlying permutation domain. One may use different lifts for
different elements of the acting group. -/
theorem origin [Fintype I] [Nontrivial W] (hs : σ.Simple) : Nonempty (Origin H σ) := by
  classical
  obtain ⟨s,i,onto,unique⟩ := C.coordinate hs
  let B := C.preimage S s i
  have witnesses (x : B) : ∃ a : S.A, ∃ v : I → V,
      a.val = x.val ∧ v ∈ C.supported s ∧ v i = S.project a := by
    obtain ⟨a,ha,v,hv,he⟩ := x.property
    exact ⟨a,v,ha,hv,he⟩
  choose a v ha hv he using witnesses
  let f := fun x : B => C.project (v x)
  have read (x : B) (b : S.A) (hb : b.val = x.val) (w : I → V)
      (hw : w ∈ C.supported s) (hi : w i = S.project b) : f x = C.project w := by
    have eq : a x = b := Subtype.ext ((ha x).trans hb.symm)
    exact unique _ (hv x) _ hw (by rw [he,hi,eq])
  have move {d : D} {e : E} {g : H} (hg : Realizes H ρ S.A S.project g d)
      (hd : Follows ρ σ C.domain C.project d e) : Realizes H σ B f g e := by
    intro x
    obtain ⟨b,hb,hq⟩ := hg (a x)
    obtain ⟨hw,hu⟩ := C.supported_lift s hd _ (hv x)
    have hi : ρ.act d (v x i) = S.project b := by rw [he,hq]
    let y : B := ⟨b.val,b,rfl,_,hw,hi⟩
    exact ⟨y,by rw [← ha x]; exact hb,(read y b rfl _ hw hi).trans hu⟩
  refine ⟨⟨B,f,?_,?_,?_⟩⟩
  · intro x y
    refine (read _ (a x * a y) ?_ _ ((C.supported s).add_mem (hv x) (hv y)) ?_).trans
      (map_add C.project _ _)
    · rw [Subgroup.coe_mul,ha,ha,Subgroup.coe_mul]
    · rw [Pi.add_apply,he,he,S.mul]
  · intro w
    obtain ⟨z,hz,rfl⟩ := onto.ge (Submodule.mem_top (x := w))
    obtain ⟨b,hb⟩ := S.onto (z i)
    exact ⟨⟨b.val,b,rfl,z,hz,hb.symm⟩,read _ b rfl _ hz hb.symm⟩
  · intro e
    obtain ⟨d,hd,hi⟩ := C.lift e
    obtain ⟨g,hg,hj⟩ := S.lift d
    exact ⟨g,move hg hd,move hj hi⟩

end Copies

end GI.Vector.Source
