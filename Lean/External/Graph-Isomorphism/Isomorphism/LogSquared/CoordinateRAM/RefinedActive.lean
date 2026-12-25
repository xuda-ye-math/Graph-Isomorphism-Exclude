module

public import Isomorphism.LogSquared.CoordinateRAM.RefinedSpectral

@[expose] public section

/-! # Collect the dependent active factors in their listed order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

variable {y : α → ChiefJob} (h : ChartData Γ y) (i : ∀ b, Index (y b))
    (hi : Num Γ (fun b => (i b).val))

def BlockTable (Γ : Formula.Context α) {y : α → ChiefJob}
    (a : ∀ b, (y b).D.activeSlots) (A : ∀ b, Physical.ActiveEnd (y b).D (a b)) :=
  Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
    (fun b => LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis
      (Physical.onActive (y b).D (a b) (A b)))

abbrev Preserves (y : ChiefJob) (i : Index y) :=
  Physical.preservesAt y.D y.covers y.main i

def ReadsLocalBlocks : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    ∃ A : ∀ b, Physical.ActiveEnd (y b).D (a b),
      (∀ b, Preserves (y b) (i b) (a b) (A b)) ∧ BlockTable Γ (y := y) a A

theorem assembleListed {X : Type} {F : X → Type} (l : List X) (nd : l.Nodup)
    (full : ∀ x, x ∈ l) (f : ∀ k, F (l.get k)) :
    ∃ A : ∀ x, F x, ∀ k, A (l.get k) = f k := by
  have all (x : X) : ∃ v : F x, ∀ k (h : x = l.get k), h ▸ v = f k := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (full x)
    refine ⟨f j,?_⟩
    intro k hk
    obtain rfl := nd.get_inj_iff.mp hk
    rfl
  choose A h using all
  exact ⟨A,fun k => h _ k rfl⟩

abbrev activeMatrix (z : ChiefJob) (A : ∀ a, Physical.ActiveEnd z.D a)
    (a : z.D.activeSlots) :=
  LinearMap.toMatrixAlgEquiv z.N.ambientFourthBasis (Physical.onActive z.D a (A a))

include h hi in
theorem activeProduct (read : ReadsLocalBlocks) :
    ∃ A : ∀ b a, Physical.ActiveEnd (y b).D a,
      (∀ b a, Preserves (y b) (i b) a (A b a)) ∧
      Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
        (fun b => ((y b).D.activeRows.map (activeMatrix (y b) (A b))).prod) := by
  let n := fun b => (y b).D.activeRows.length
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  obtain ⟨f,hf,t⟩ := read _ (h.pull _ inc) (fun z => i z.1) (hi.liftFin n)
    (fun z => (y z.1).D.activeRows.get z.2) ⟨Sigma.snd,Num.finIndex Γ n,fun _ => rfl⟩
  choose A eq using fun b => assembleListed (F := Physical.ActiveEnd (y b).D)
    (y b).D.activeRows (y b).D.activeRows_spec.nodup (y b).D.activeRows_spec.full
    (fun k => f ⟨b,k⟩)
  refine ⟨A,?_,?_⟩
  · intro b a
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp ((y b).D.activeRows_spec.full a)
    rw [eq]
    exact hf ⟨b,k⟩
  refine Spectral.Table.product (h.data.scalarBasis (fun b => (y b).D))
    (layers h).fourthLength (fun b => (y b).N.fourthRows_spec)
    (fun b => (y b).D.activeRows) (fun b => activeMatrix (y b) (A b)) (layers h).activeLength ?_
  apply Word.congr t
  intro z
  dsimp only [activeMatrix]
  rw [eq z.1 z.2]

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
