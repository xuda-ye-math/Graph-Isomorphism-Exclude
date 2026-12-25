module

public import Isomorphism.LogSquared.CoordinateRAM.DualOrbit
public import Isomorphism.LogSquared.CoordinateRAM.PairedList
public import GIReduce.LogSquared.Coordinates.OrbitRows
public import GIReduce.LogSquared.Coordinates.SlotPivots

@[expose] public section

/-! # From one readable seed and the search cap to all the fourth-power covectors -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay

open GI.RAM GI.RAM.Formula GI.RAM.Quartic GI.RAM.Quartic.Elimination
open GI.FiniteAlgebra Module
variable {α : Type} {Γ : Context α} {p n : α → ℕ} [∀ i, Fact (p i).Prime]

open GI.LogSquared.Coordinates.Native.TensorIndex
variable {k : α → ℕ} {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {b : ∀ i, Basis (Fin (n i)) (K i) (V i)}
    {a : ∀ i, V i ≃ₗ[K i] V i}

open GI.LogSquared.Classical.Natural GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    {m : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    {x : ∀ i, Dual (K i) (V i)}
open GI.LogSquared.Classical GI.LogSquared.Classical.Twist.Data
variable [∀ i, FiniteDimensional (K i) (V i)]
    {s : ∀ i, List (G i)} {cap : α → ℕ}
    {t : ∀ i, List (Fourth (K i) (Dual (K i) (V i)))}

theorem seedList (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (inv : InverseTable Γ c b π u Q) (hx : Entries Γ c b x)
    (hs : PermList Γ (fun i => (s i).map (u i))) (hcap : Num Γ cap)
    (seed : ∀ i, FromSeed (Q i) ((s i).map (π i)) (x i) (cap i) (t i)) :
    PairedList Γ c b t := by
  classical
  let l := fun i => orbitRows (Q i) ((s i).map (π i)) (x i) (cap i)
  let fs := fun i => List.ofFn (b i).dualBasis.dualBasis
  have sep (i) : Spans (K i) (fs i) :=
    GI.LogSquared.Coordinates.Native.SlotFrame.spanning (b i).dualBasis.dualBasis
  have h := orbit (s := s) hc hn hm inv hx (fun i => (seed i).nonzero) hs hcap l
    (fun i => (seed i).short) fs sep
    (fun i => fromSearch _ _ _ _ (seed i).nonzero _ (sep i))
  have e : (fun i => dualProducts (l i)) = t := funext fun i => (seed i).output
  rw [← e]
  exact viaDualProducts hc hn h

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
