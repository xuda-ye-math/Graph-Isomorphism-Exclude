module

public import GITheory.Position.Algebra.Quotient
public import GITheory.Position.Algebra.Rotation

@[expose] public section

/-!
# Reducing a lift cover and all its tests modulo the first layer

The same group and projection can be retained. Surjectivity on the new
coefficient units follows from the exact kernel calculation.
-/

namespace GI.Position.LiftCover

universe u v

variable {E R : Type*} {S : Type u} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

theorem reduced_normalizes (g : E) (b : M.reducedCoeff.range) :
    M.reducedAct g * (b : M.Reduced) * M.reducedAct g⁻¹ ∈ M.reducedCoeff.range := by
  obtain ⟨a,ha⟩ := b.property
  rw [← ha]
  refine ⟨M.conjugate g a,?_⟩
  change M.π _ = M.π (M.element g) * M.π (M.coefficient a) * M.π (M.element g⁻¹)
  rw [← map_mul, ← map_mul]
  rfl

variable [Finite R]

def reduce : LiftCover E S M.Reduced where
  q := M.q
  onto := M.onto
  B := M.reducedCoeff.range
  act := M.reducedAct
  normalizes := M.reduced_normalizes
  kernel g h := ⟨⟨M.act g,M.kernel g h⟩,rfl⟩
  realizes u := by
    obtain ⟨v,hv⟩ := Power.units M.reducedCoeff M.reduced_kernel u
    obtain ⟨g,hg,h⟩ := M.realizes v
    refine ⟨g,hg,?_⟩
    have he : M.element g = M.coefficient v.val := Subtype.ext h
    change M.π (M.element g) = _
    rw [he]
    exact hv

theorem reduce_semisimple : IsSemisimpleRing M.reduce.B :=
  Power.semisimple M.reducedCoeff M.reduced_kernel

theorem reduce_mem {L : Subgroup S} {g : E} (h : M.act g ∈ M.span L) :
    M.reduce.act g ∈ M.reduce.span L := by
  let N := (M.reduce.span L).comap M.π.toAddMonoidHom
  let Q := N.map M.total.subtype.toAddMonoidHom
  have hs : M.act g ∈ Q := by
    refine M.span_induction (p := fun r => r ∈ Q) ?_ Q.zero_mem
      (fun _ _ => Q.add_mem) (fun _ => Q.neg_mem) h
    intro x hx b
    refine ⟨M.element x * M.coefficient b,?_,rfl⟩
    change M.π (M.element x * M.coefficient b) ∈ M.reduce.span L
    rw [map_mul]
    exact M.reduce.term (g := x) hx (M.reducedCoeff.rangeRestrict b)
  obtain ⟨z,hz,hg⟩ := hs
  have he : z = M.element g := Subtype.ext hg
  rw [he] at hz
  exact hz

variable {A X : Type v} [Group A] [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem reduce_tests {f : S →* Wreath A X} {I : Finset X} {K : Subgroup S}
    (h : M.Passes f I K) : M.reduce.Passes f I K :=
  fun J hd hj g hg => M.reduce_mem (h J hd hj g hg)

theorem killed_modulo [Finite S] (base : DoubleTest.{u,v}) (f : S →* Wreath A X)
    (hf : Function.Injective f) (K : Subgroup S) [Group.IsPerfect K]
    (I : Finset X) (hk : (WreathAction.slots f).support K ⊆ I) (h : M.Passes f I K) :
    ∃ H : Subgroup E, H.map M.q = K ∧ ∀ g ∈ H, M.act g - 1 ∈ M.layer 1 := by
  let : Finite M.Reduced := Finite.of_surjective M.π Ideal.Quotient.mk_surjective
  let := M.reduce_semisimple
  obtain ⟨H,hH,hh⟩ := M.reduce.semisimple base f hf K I hk (M.reduce_tests h)
  exact ⟨H,hH,fun g hg => (M.reduced_act_iff g).mp (hh hg)⟩

end GI.Position.LiftCover
