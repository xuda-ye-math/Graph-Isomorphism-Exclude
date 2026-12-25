module

public import GIE.Positions.Bound
public import GIE.Scalars.Image
public import GIE.Machine.First

@[expose] public section

/-! # Select a nonzero prime-field row after projection to the leaf -/

noncomputable section
namespace GIE.Positions

set_option maxHeartbeats 950000
set_option maxRecDepth 4800
set_option exponentiation.threshold 4096
open GI GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.LogSquared.Wide.Wire.LeafPlay GI.Vector.Affine GI.Vector.Affine.Frame.Chief
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped Classical
variable (x : Root)
open scoped Root

open GIE.Machine

def composite : x.N.V →ₗ[ZMod x.p] x.last.child.V :=
  ((operator x).restrictScalars (ZMod x.p)).comp x.last.project

theorem live : ∃ v, composite x v ≠ 0 := by
  by_contra! h
  apply operator_ne x
  ext v
  obtain ⟨w,rfl⟩ := x.last.onto v
  exact h w

abbrev rows := x.last.child.coords.tests.length

def row (i : Fin (rows x)) : Dual (ZMod x.p) x.N.V :=
  (x.last.child.coords.tests.get i).comp (composite x)

def useful (i : Fin (rows x)) := ∃ v ∈ x.N.coords.gens, row x i v ≠ 0

theorem found : ∃ i, useful x i := by
  obtain ⟨v,hv⟩ := live x
  by_contra h
  apply hv
  apply x.last.child.coords.separates
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  exact x.N.coords.zero_of_gens (row x i)
    (fun w hw => Classical.byContradiction fun e => h ⟨i,w,hw,e⟩) v

abbrev index := first (found x)
abbrev seed := row x (index x)

theorem hits : ∃ v, seed x v ≠ 0 := by
  obtain ⟨v,_,hv⟩ := first_hit (found x)
  exact ⟨v,hv⟩

def radius := cost + 4

theorem stabilizes (main : GI.CFSG) {b : ℕ} (hd : x.d ≤ b) (h : x.N.dimension ≤ (b+2)^2)
    {L : Type} [Group L] [Finite L] (S : GI.Vector.Source.Origin L x.N.action)
    (π : L →* Equiv.Perm (Fin b)) (hπ : Function.Injective π) :
    ∃ H : Subgroup x.N.G, H.index ≤ (Scales.mk b).P^radius ∧
      ∀ g ∈ H, ∀ v, seed x (x.N.action.act g v) = seed x v := by
  obtain ⟨H,hH,a⟩ := bound x main hd h S π hπ
  let T := S.pull x.last.child.action x.last.embed x.last.project x.last.onto x.last.equivariant
  have nz : ∃ v, (operator x).toAddMonoidHom v ≠ 0 := by
    obtain ⟨v,hv⟩ := live x
    exact ⟨x.last.project v,hv⟩
  obtain ⟨J,hJ,sj⟩ := Scalars.index_exact T π hπ H (operator x).toAddMonoidHom nz a
  refine ⟨J.map x.last.embed,?_,?_⟩
  · rw [Subgroup.index_map_of_injective _ x.last.faithful]
    let s := Scales.mk b
    have hp : b+2 ≤ s.P := s.degree_le_P
    have ha := Nat.pow_le_pow_left hp 2
    apply (Nat.mul_le_mul (hJ.trans (Nat.mul_le_mul
      ((show b*b ≤ (b+2)^2 by nlinarith).trans ha) hH)) (x.last.index_le.trans (h.trans ha))).trans
    rw [← pow_add,← pow_add,show 2+cost+2 = radius from by unfold radius; omega]
  · rintro _ ⟨g,hg,rfl⟩ v
    apply congrArg (x.last.child.coords.tests.get (index x))
    change operator x (x.last.project (x.N.action.act (x.last.embed g) v)) =
      operator x (x.last.project v)
    rw [x.last.equivariant]
    exact sj g hg _

end GIE.Positions
