module

public import GITheory.LogSquared.Classical.Heads

@[expose] public section

/-!
# Differences of opposite translations generate the whole additive space
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

structure Chart (P : Plane Q) : Prop where
  pair : ∀ t : F, ∃ a b : P.rest, -polar Q a.val b.val = t
  upper : ∀ c : P.rest, ∃ h : omegaGroup Q, h.val P.u = P.u ∧
    h.val P.v = P.v + c.val + (-Q c.val) • P.u ∧
    ∀ w : P.rest, h.val w.val = w.val + (-polar Q w.val c.val) • P.u
  lower : ∀ c : P.rest, ∃ h : omegaGroup Q,
    h.val P.u = P.u + c.val + (-Q c.val) • P.v

namespace Chart
variable {P : Plane Q} (A : Chart P)
include A

theorem rest_mem (S : AddSubgroup W)
    (hs : ∀ h : omegaGroup Q, h.val P.u ∈ S) :
    (∀ t : F, t • P.v ∈ S) ∧ ∀ c : P.rest, c.val ∈ S := by
  have e : P.u ∈ S := hs 1
  have row (c : P.rest) : c.val + (-Q c.val) • P.v ∈ S := by
    obtain ⟨h,hh⟩ := A.lower c
    have hm := hs h
    rw [hh,add_assoc] at hm
    exact (S.add_mem_cancel_left e).mp hm
  have axis (t : F) : t • P.v ∈ S := by
    obtain ⟨a,b,rfl⟩ := A.pair t
    have hm := S.sub_mem (S.sub_mem (row (a+b)) (row a)) (row b)
    rw [Submodule.coe_add,QuadraticMap.map_add Q] at hm
    rw [show a.val + b.val + (-(Q a.val + Q b.val + polar Q a.val b.val)) • P.v -
        (a.val + (-Q a.val) • P.v) - (b.val + (-Q b.val) • P.v) =
          (-polar Q a.val b.val) • P.v by simp only [neg_smul,add_smul]; abel] at hm
    exact hm
  have rest (c : P.rest) : c.val ∈ S := (S.add_mem_cancel_right
    (axis (-Q c.val))).mp (row c)
  exact ⟨axis,rest⟩

theorem span (S : AddSubgroup W)
    (hs : ∀ h : omegaGroup Q, h.val P.u ∈ S) (v : W) : v ∈ S := by
  obtain ⟨axis,rest⟩ := A.rest_mem S hs
  have top (t : F) : t • P.u ∈ S := by
    obtain ⟨w,c,rfl⟩ := A.pair t
    obtain ⟨h,_,_,hw⟩ := A.upper c
    have acted := (A.rest_mem (S.comap h.val.toLinearMap.toAddMonoidHom)
      (fun g => hs (h*g))).2 w
    change h.val w.val ∈ S at acted
    rw [hw] at acted
    exact (S.add_mem_cancel_left (rest w)).mp acted
  obtain ⟨x,rfl⟩ := P.surjective v
  exact S.add_mem (S.add_mem (top x.1.1) (axis x.1.2)) (rest x.2)

end Chart

end GI.LogSquared.Classical.Polar
