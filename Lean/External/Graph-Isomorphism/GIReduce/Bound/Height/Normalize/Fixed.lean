module

public import GIReduce.Bound.Height.Normalize.Witness

@[expose] public section

/-!
# The two restricted sides at a common fixed point

The side restrictions are applied to the paired coset before
normalization. Agreement of their individual projections suffices
to obtain coverage on both shifted sides of the normalized group.
-/

namespace GI.Faithful.Linked.Presented.Side.Join

variable {G Q : Type} [Group G] [Group Q] [Finite G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} {A B : x.Side} {Φ : ℝ} (J : A.Join B Φ)
    (z : GeneratorCoset (A.Product B)) (u : Perm n)

def firstSet : Set (A.Product B) :=
  {p | p ∈ z.solutions ∧ p.1 ∈ J.first.schedule.expanded}

def secondSet : Set (A.Product B) :=
  {p | p ∈ z.solutions ∧ p.2 ∈ J.second.schedule.expanded}

structure Fixed : Prop where
  contains : J.expanded u ⊆ z.solutions
  left : z.solutions ⊆ A.envelope B u (J.firstSet z)
  right : z.solutions ⊆ A.envelope B u (J.secondSet z)

variable (hz : z.solutions ⊆ A.equality B u)

def firstShift := (A.common_left B z u hz).shifted J.first.schedule z.rep.1

def secondShift := (A.common_right B z).shifted J.second.schedule z.rep.2

theorem first_preimage : A.put B z u hz ⁻¹' J.firstSet z = J.firstShift z u hz := by
  ext g
  exact ⟨fun h => h.2,fun h => ⟨A.put_mem B z u hz g,h⟩⟩

theorem second_preimage : A.put B z u hz ⁻¹' J.secondSet z = J.secondShift z := by
  ext g
  exact ⟨fun h => h.2,fun h => ⟨A.put_mem B z u hz g,h⟩⟩

variable (h : J.Fixed z u)
include h hz

theorem first_cover : (A.common_left B z u hz).Covers J.first.schedule := by
  apply Common.Inside.covers_of_shifted _ _ z.rep.1
  intro i g
  obtain ⟨v,hv,he⟩ := A.kernel_witness B z u hz (J.firstSet z) (fun _ h => h.1) h.left i g
  exact ⟨v,hv.2,he⟩

theorem second_cover : (A.common_right B z).Covers J.second.schedule := by
  apply Common.Inside.covers_of_shifted _ _ z.rep.2
  intro i g
  obtain ⟨v,hv,he⟩ := A.kernel_witness B z u hz (J.secondSet z) (fun _ h => h.1) h.right i g
  exact ⟨v,hv.2,he⟩

theorem recover {w : Answer (A.normalized B z).group}
    (hw : values w = J.firstShift z u hz ∩ J.secondShift z) :
    values (A.restorePair B z u hz w) = J.expanded u := by
  rw [A.restorePair_exact,hw]
  ext p
  constructor
  · rintro ⟨g,⟨ha,hb⟩,rfl⟩
    exact ⟨ha,hb,hz (A.put_mem B z u hz g)⟩
  intro hp
  obtain ⟨g,rfl⟩ := A.put_onto B z u hz (h.contains hp)
  exact ⟨g,⟨hp.1,hp.2.1⟩,rfl⟩

end GI.Faithful.Linked.Presented.Side.Join
