module

public import Isomorphism.LogSquared.CoordinateRAM.GatherForms
public import Isomorphism.LogSquared.CoordinateRAM.DualOrbit
public import GIReduce.LogSquared.Coordinates.OrbitLength

@[expose] public section

/-! # Close the seeds under the displayed generators and discard repeated lines -/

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

open GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation.Affine
variable {s t : ∀ i, List (Dual (K i) (V i))}
    {x : ∀ i, Dual (K i) (V i)}

open GI.LogSquared.Classical.Natural GI.LogSquared.Classical GI.LogSquared.Classical.Twist.Data
open GI.Faithful GI.RAM.First.Affine.Chart Submodule
variable {G J : α → Type} [∀ i, Group (G i)] [∀ i, Group (J i)]
    {m cap : α → ℕ} {π : ∀ i, G i →* J i} {u : ∀ i, G i →* Perm (m i)}
    {Q : ∀ i, ProjectiveRight (K i) (J i) (V i)}
    [∀ i, DecidableEq (Dual (K i) (V i))]
    {gens : ∀ i, List (G i)} {fs : ∀ i, List (Dual (K i) (Dual (K i) (V i)))}
    (hc : Nonunit.Visible Γ c) (hn : Num Γ n) (hm : Num Γ m)
    (inv : InverseTable Γ c b π u Q) (hg : PermList Γ (fun i => (gens i).map (u i)))
    (hcap : Num Γ cap) (w : FormList Γ c b s) (sep : ∀ i, Spans (K i) (fs i))
    (bound : ∀ i, ∀ x ∈ s i, x ≠ 0 ∧
      Covered ((dualAction (Q i)).subspaces.act (K i ∙ x)) (cap i))
include hc hn hm inv hg hcap w sep bound

theorem joinOrbits : FormList Γ c b (fun i =>
    joined (dualAction (Q i)) (fs i) ((gens i).map (π i)) (cap i) (s i)) := by
  let l := fun i => (s i).length
  let f := fun i x => readLines (dualAction (Q i)) x
    (search (dualAction (Q i)) (fs i) x ((gens i).map (π i)) (cap i))
  let a := fun z : Σ i, Fin (l i) => (s z.1).get z.2
  have h (z) := bound z.1 (a z) (List.get_mem _ z.2)
  have v : Inclusion Γ (Γ.bindFin l) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have hx : Entries (Γ.bindFin l) (fun z => c z.1) (fun z => b z.1) a := by
    intro β Δ e t r hr
    exact w.grid _ (chain v t) (fun z => (e z).2) r ((Num.finIndex Γ l).weaken t) hr
  unfold joined
  refine gatherForms (b := b) (c := c) s f hn w.count ?_
  refine orbit (Γ := Γ.bindFin l) (K := fun z => K z.1) (V := fun z => V z.1)
    (c := fun z => c z.1) (b := fun z => b z.1) (x := a)
    (Q := fun z => Q z.1) (π := fun z => π z.1) (u := fun z => u z.1)
    (s := fun z => gens z.1) (hc.weaken v) (hn.weaken v) (hm.weaken v) ?_
    ?_ (fun z => (h z).1)
    (hg.liftFin l) (hcap.weaken v) (fun z => f z.1 (a z)) ?_
    (fun z => fs z.1) (fun z => sep z.1) (fun _ => rfl)
  · intro β Δ e t g hv r j hr hj
    exact inv _ (chain v t) g hv r j hr hj
  · exact @hx
  · exact fun z => orbitLength (dualAction (Q z.1)) (fs z.1) ((gens z.1).map (π z.1))
      (a z) (cap z.1) (sep z.1) (h z).1 (h z).2

theorem orbitOutput : FormList Γ c b (fun i =>
    output (dualAction (Q i)) (fs i) ((gens i).map (π i)) (cap i) (s i)) := by
  have r := joinOrbits (π := π) (u := u) (Q := Q) (gens := gens)
    hc hn hm (@inv) hg hcap w sep bound
  exact uniqueForms hc hn r
    (fun i => joined_ne (dualAction (Q i)) (bound i) (fs i) ((gens i).map (π i))) sep

end GI.LogSquared.Wide.Wire.CoordinatePlay.TensorPlay
end
