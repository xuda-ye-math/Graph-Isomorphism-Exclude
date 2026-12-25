module

public import GIE.Simple.Projection

@[expose] public section

/-! # An alphabet for the action of each automorphism group -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

structure Alphabet (T : Type) [Group T] (u : ℕ) where
  t : T
  nt : t ≠ 1
  perm : MulAut T →* Perm (Fin u)
  visible : ∃ (v : T) (i : Fin u), perm (MulAut.conj v) i ≠ i

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)
variable [DecidableEq T] (A : Alphabet T u)

abbrev dest (i : Fin r) (g : q.R) := Factors.target (action c) A.t i g

abbrev spin (i : Fin r) (g : q.R) := Factors.transport (action c) A.t A.nt i g

abbrev move (i : Fin r) (g : q.R) := A.perm (spin c A i g)

theorem move_mul (i : Fin r) (g h : q.R) :
    move c A i (g*h) = move c A (dest c A i g) h * move c A i g := by
  rw [move,spin,Factors.transport_mul,map_mul]

def points : RightAction q.R (Fin (r*u)) where
  act x g := tag (dest c A (column x) g) (move c A (column x) g (point x))
  act_one x := by
    rw [move,spin,Factors.transport_one,map_one,Perm.one_apply,
      show dest c A (column x) 1 = column x from (Factors.parents _ _ A.nt).act_one _,tag_point]
  act_mul x g h := by
    rw [move_mul,Perm.mul_apply,column_tag,point_tag,
      show dest c A (column x) (g*h) = dest c A (dest c A (column x) g) h from
        (Factors.parents _ _ A.nt).act_mul _ _ _]

theorem at_point (i : Fin r) (x : Fin u) (g : q.R) :
    (points c A).act (tag i x) g = tag (dest c A i g) (move c A i g x) := by
  simp only [points,column_tag,point_tag]

theorem inner_at (g : q.R) (y : Fin r → T) (h : action c g = MulAut.conj y)
    (i : Fin r) (x : Fin u) :
    (points c A).act (tag i x) g = tag i (A.perm (MulAut.conj (y i)⁻¹) x) := by
  rw [at_point,move,spin,dest,Factors.target_inner _ _ A.nt _ _ h,Factors.transport_inner _ _ _ _ _ h]

theorem evaluate (g : q.R) (hg : g ∈ q.P) (x : q.overlap) (i : Fin r) :
    spin c A i g (proj c i x) = proj c (dest c A i g) (rotated g⁻¹ (q.P.inv_mem hg) x) := by
  change Factors.entry (action c) A.t i g (coeff c x.val i) = coeff c _ _
  rw [Factors.evaluate _ _ A.nt,Subgroup.subtype_apply,rotate]

theorem kills : q.B ≤ (points c A).toPerm.ker := by
  intro g hg
  apply ((points c A).ker_iff_fixed _).mpr
  intro x
  obtain ⟨i,y,rfl⟩ := exists_tag x
  have b : action c g = MulAut.conj (1 : Fin r → T) := by rw [kernel c hg,map_one]
  rw [inner_at c A _ _ b,Pi.one_apply,inv_one,map_one,map_one,Perm.one_apply]

theorem detects (hr : 0 < r) : ∃ g ∈ q.U, (points c A).toPerm g ≠ 1 := by
  obtain ⟨x,k,hk⟩ := A.visible
  obtain ⟨g,hg⟩ := onto c (fun _ => x⁻¹)
  refine ⟨g.val,g.property,fun e => hk ?_⟩
  let i : Fin r := ⟨0,hr⟩
  have h := ((points c A).ker_iff_fixed _).mp e (tag i k)
  rw [inner_at c A _ _ (inner c g),hg,inv_inv] at h
  exact (tag_injective i) h

def detector (hr : 0 < r) : Detector q :=
  ⟨r*u,(points c A).toPerm,kills c A,detects c A hr⟩

end Chart

end GIE.Descent.Gap
