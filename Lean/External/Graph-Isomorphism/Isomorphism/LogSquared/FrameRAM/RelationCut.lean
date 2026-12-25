module

public import Isomorphism.LogSquared.FrameRAM.RelationColumn

@[expose] public section

/-! # Restrict any candidate list to the simultaneous kernel -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open Blocks.Sections
namespace Relations
variable {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {A W : α → Type} [∀ i, Ring (A i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Algebra (ZMod (p i)) (A i)] [∀ i, Module (A i) (W i)]
    [∀ i, Module (ZMod (p i)) (W i)] [∀ i, IsScalarTower (ZMod (p i)) (A i) (W i)]
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (A i)}
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (W i)}
    {l : ∀ i, List (A i)} {s : ∀ i, List (W i)}

set_option maxHeartbeats 600000 in
theorem compute (u : Shown Γ a) (h : Shown Γ b)
    (hl : Word Γ (fun i => matrix (a i) (l i))) (hs : Word Γ (fun i => matrix (b i) (s i)))
    (act : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (x : ∀ i, A (e i)) (v : ∀ i, W (e i)),
      Word Δ (fun i => vector (a (e i)) (x i)) → Word Δ (fun i => vector (b (e i)) (v i)) →
      Word Δ (fun i => vector (b (e i)) (x i • v i))) :
    Word Γ (fun i => matrix (b i)
      (CyclicValues.rows (ZMod (p i)) (axes (b i)) (l i) (s i))) := by
  let r := fun i => (s i).length
  let t := fun z : Σ i, Fin (r i) => (l z.1).length
  let y := fun z : Σ i, Fin (r i) => (s z.1).get z.2
  have inc : Inclusion Γ ((Γ.bindFin r).bindFin t) (Sigma.fst ∘ Sigma.fst) :=
    ⟨some ∘ some,fun _ _ => rfl⟩
  have x := (u.liftFin r).entries (r := fun z => l z.1) (hl.liftFin r)
  have raw := act inc _ (fun w => y w.1) x ((h.entries hs).liftFin t)
  have mat := Elimination.map_rows (p := fun z => p z.1) (V := fun z => W z.1)
    (l := fun z => l z.1) (cs := fun z => (axes (b z.1)).tests)
    (fun z q => q • y z) ((Elimination.count hl).liftFin r) raw
  let cs := fun i => CyclicValues.probes (axes (b i)) (l i)
  have test := Elimination.map_rows (p := p) (V := W) (l := s) (cs := cs) (fun _ => id)
    (Elimination.count hs) (column (Γ := Γ.bindFin r) (p := fun z => p z.1) (A := fun z => A z.1)
      (W := fun z => W z.1) (l := fun z => l z.1) (h.liftFin r) y mat)
  have hc : Num Γ (fun i => (cs i).length) :=
    ((Elimination.count hl).mul h.width).congr fun _ => (CyclicValues.probe_length ..).symm
  apply (Elimination.kernel_with cs (fun i => (axes (b i)).tests) s h.prime hc h.width
    (test.congr fun _ => by rw [List.map_id]) hs).congr
  intro i
  rfl

end Relations

end GI.LogSquared.FrameRAM
end
