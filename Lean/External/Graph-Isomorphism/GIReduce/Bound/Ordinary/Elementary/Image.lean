module

public import GIReduce.Bound.Ordinary.Elementary.Silent

@[expose] public section

/-!
# The faithful linear image of a visible perfect equation

The identification of the perfect section with its actual subgroup
of the linear image uses the two maps from the same upper group.
Descent of a silent affine equation is proved for an arbitrary
surjection, so it also applies to quotients of the input positions.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {x : Job N}

namespace Job.Seed

variable (w : x.Seed)

noncomputable def coreEquiv : w.core ≃* w.S :=
  let e : w.linear.range = w.core := by
    rw [linear,MonoidHom.range_comp,w.U.range_subtype]
  (((MulEquiv.subgroupCongr e.symm).trans
    (QuotientGroup.quotientKerEquivRange w.linear).symm).trans
      (QuotientGroup.quotientMulEquivOfEq w.kernel_eq)).trans
        (QuotientGroup.quotientKerEquivOfSurjective w.project w.onto)

instance corePerfect : Group.IsPerfect w.core :=
  Group.IsPerfect.ofSurjective (f := w.coreEquiv.symm.toMonoidHom) w.coreEquiv.symm.surjective

end Job.Seed

namespace Job

variable (x : Job N) {H : Type} [Group H] (q : N.G →* H)
    (h : Silent N.action x.f q.ker)

include h in
theorem descend_eq {g u : N.G} (he : q g = q u) :
    N.action.act g = N.action.act u ∧ x.f g = x.f u := by
  have hi : g*u⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨LinearMap.ext fun v => ?_,(N.action.cocycle_fiber _ x.cocycle u g).mp (h.2 _ hi)⟩
  simpa only [← N.action.act_mul,inv_mul_cancel_right] using
    congrArg (N.action.act u) (h.1 _ hi v)

include h in
theorem descends (hq : Function.Surjective q) :
    ∃ (ρ : LinearRight (ZMod p) H N.V) (f : H → N.V),
      (∀ g, ρ.act (q g) = N.action.act g ∧ f (q g) = x.f g) ∧
      ρ.Cocycle f ∧ (ρ.Simple ↔ N.action.Simple) ∧
      (Principal ρ f ↔ Principal N.action x.f) ∧
      q ⁻¹' {g | f g = x.target} = x.solutions := by
  have hqr := hq
  choose r hr using hqr
  have he (g : N.G) := x.descend_eq q h (hr (q g))
  let ρ : LinearRight (ZMod p) H N.V := {
    act := fun g => N.action.act (r g)
    act_one := fun v => by
      rw [← map_one q,(he 1).1,N.action.act_one]
    act_mul := fun a b v => by
      obtain ⟨g,rfl⟩ := hq a
      obtain ⟨u,rfl⟩ := hq b
      rw [← map_mul,(he _).1,(he _).1,(he _).1,N.action.act_mul] }
  let f : H → N.V := fun g => x.f (r g)
  have ha (g : N.G) : ρ.act (q g) = N.action.act g := (he g).1
  have hf (g : N.G) : f (q g) = x.f g := (he g).2
  refine ⟨ρ,f,he,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro a b
    obtain ⟨g,rfl⟩ := hq a
    obtain ⟨u,rfl⟩ := hq b
    rw [← map_mul,hf,hf,hf,ha,x.cocycle]
  · exact fun hs L hl => hs L fun g => hl (r g)
  · intro hs L hl
    exact hs L fun g => by rw [← ha]; exact hl _
  · rintro ⟨v,hv⟩
    exact ⟨v,fun g => by rw [← ha,← hf,hv]⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,fun g => hv (r g)⟩
  · ext g
    exact (congrArg (· = x.target) (hf g)).to_iff

end Job
end GI.Vector.Affine
