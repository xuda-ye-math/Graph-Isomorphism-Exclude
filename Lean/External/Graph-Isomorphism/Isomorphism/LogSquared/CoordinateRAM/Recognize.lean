module

public import Isomorphism.LogSquared.FactorRAM.Detect

@[expose] public section

/-! # Test the alternating condition on a displayed simple quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Height
open GI.Quartic.Large.Linear.Engine.Order (binary_order)
open GI.Height.Compute GI.Vector.Affine.Search

def large (T : Type) [Group T] : Prop :=
  ∃ n : ℕ, 9 ≤ n ∧ Nonempty (T ≃* alternatingGroup (Fin n))

open scoped _root_.Classical
theorem largeTest (v : α → Atom.View) (s : ∀ i, List (v i).G)
    (hs : ∀ i, listGroup (s i) = ⊤)
    {T : α → Type} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (φ : ∀ i, (v i).G →* T i) (hφ : ∀ i, Function.Surjective (φ i))
    (t : ∀ i, List (v i).G) (ht : ∀ i, listGroup (t i) = (φ i).ker)
    (hn : Num Γ (fun i => (v i).n)) (hg : Shown Γ v s) (hu : Shown Γ v t) :
    Num Γ (fun i => bit (large (T i))) := by
  let E := fun i => Enumerate.model (v i) (s i) (hs i) (φ i) (hφ i) (t i) (ht i)
  let V := fun i => Enumerate.view (E i)
  choose e _ using fun i => (E i).simple
  let : ∀ i, IsSimpleGroup (V i).G := fun i => (e i).isSimpleGroup
  let : ∀ i, Group.IsPerfect (V i).G := fun i =>
    Group.IsPerfect.ofSurjective (f := (e i).symm.toMonoidHom) (e i).symm.surjective
  have raw := Enumerate.presentation v s hs φ hφ t ht hn hg hu
  have test := recognized binary_order (trials binary_order) profiles V (fun i => (E i).gens)
    (fun i => (E i).generated) (Labels.readNat raw).1 (Labels.readNat raw).2
  apply (bit_not (bit_isZero test)).congr
  intro i
  apply congrArg bit
  apply propext
  constructor
  · intro ok
    cases he : Detect.recognize (V i).D (E i).gens (E i).generated with
    | none => exact (ok (by rw [he]; rfl)).elim
    | some n =>
      obtain ⟨hn,⟨a⟩⟩ := (Detect.recognize_iff _ _ _).mp he
      exact ⟨n,hn,⟨(e i).symm.trans a⟩⟩
  · rintro ⟨n,hn,⟨a⟩⟩
    rw [(Detect.recognize_iff (V i).D (E i).gens (E i).generated).mpr
      ⟨hn,⟨(e i).trans a⟩⟩,Option.getD_some]
    omega

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
