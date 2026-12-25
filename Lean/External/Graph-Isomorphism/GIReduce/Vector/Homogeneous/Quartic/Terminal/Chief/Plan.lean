module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Local

@[expose] public section

/-!
# Full label stabilizers with bounded position images

The formal wreath product can be large. Each actual position action
is the restriction of the moving slot permutation, with no extra
letters. Only this action needs a composition factor bound.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

variable {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {C : Chart N} {i : Fin C.count}
    {F V : Type} [Field F] [AddCommGroup V] [Module F V] {A : C.Action i F V}

abbrev Respects (D : A.LocalModel ℓ) := D.formal.Respects

end GI.Vector.Affine.Frame.Coordinate.Chart.Action.LocalModel

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]

def Family.relativeUncompressed [DecidableEq P] [DecidableEq F] [Finite F] [Algebra (ZMod p) F]
    (A : Family (N.actionOver F)) (hk : Fintype.card A.I ≤ N.action.weight^4)
    (e : Basis (Fin k) (ZMod p) F) (hl : 0 < ℓ) (hd : d.factorial ≤ 2^ℓ)
    (hs : N.action.Simple) (hn : 0 < N.dimension)
    (models : ∀ i, (A.actionOver (A.chart_limit hk) i).LocalModel ℓ)
    (hm : ∀ i, (models i).Respects)
    (setup : ℕ) (hz : setup ≤ rosterBound N.action.weight ℓ) : LocalTable N ℓ k where
  plan := {
    chart := A.chartOver (A.chart_limit hk)
    setup := setup
    limit := hz.trans (le_max_left _ _)
    localSolve x i := by
      have h := A.dimension (A.numbering i)
      rw [N.powerOver_dimension F hs hn] at h
      let z := (models i).relativeEntry e hl hd (hm i) h x
      exact ⟨z.reply,z.exact,z.short,z.work,z.bound.trans (le_max_right _ _)⟩ }
  setup := hz
  rows := hk
  exact x := (A.projectionOver (A.chart_limit hk)).matching x

namespace Join.Quartic

open GI.Vector.Source.Atoms

variable {X J : Type} {V : X ⊕ J → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]

theorem relative_model (hk : Fintype.card (scheme S L).family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card (scheme S L).family.I)) (T : ∀ j, (moving S).LocalSlot j ℓ)
    (xs : List X) (hxs : ∀ x, x ∈ xs) (hnd : xs.Nodup)
    (hsize : 2 ^ Fintype.card X ≤ N.action.weight) (hπ : N.action.left.ker ≤ π.ker) :
    (model S L hk i T xs hxs hnd hsize).Respects := by
  intro u hu
  apply Perm.ext
  intro y
  change X ⊕ (Σ b, LetterType SlotOrbit.Full.empty b) at y
  rcases y with x | ⟨⟨z,_⟩,_⟩
  · exact congrArg Sum.inl (congrArg (fun f : Perm X => f x) (MonoidHom.mem_ker.mp (hπ hu)))
  · exact Empty.elim z

end Join.Quartic
end GI.Vector.Coordinates
