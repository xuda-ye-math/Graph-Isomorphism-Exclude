module

public import Isomorphism.LogSquared.FrameRAM.MultiplicityBasis

@[expose] public section

/-! # Recover the center action and projector from the scaled matrix units -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Auxiliary.SingleExponential BasisRAM GI.RAM.Quartic.Elimination
namespace Multiplicity

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {Z C : α → Type} [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module (ZMod (p i)) (Z i)] [∀ i, Module (ZMod (p i)) (C i)]
    {K : α → Type} [∀ i, Field (K i)] [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, Module (K i) (C i)] [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)]
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i)}
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    {s : ∀ i, Summand (p i) (Z i) (C i)}

structure Visible (Γ : Formula.Context α)
    (b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (Z i))
    (c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i))
    (s : ∀ i, Summand (p i) (Z i) (C i)) : Prop where
  ambient : Shown Γ b
  field : Nonunit.Visible Γ c
  scale : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (a : ∀ i, K (e i)) (v : ∀ i, Z (e i)),
    Word Δ (fun i => vector (c (e i)) (a i)) → Word Δ (fun i => vector (b (e i)) (v i)) →
    Word Δ (fun i => vector (b (e i)) ((s (e i)).push (a i • (s (e i)).pull (v i))))

namespace Visible
variable (h : Visible Γ b c s)
include h

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)] in
theorem projection : BasisRAM.Map Γ b b (fun i => (s i).idempotent) := by
  refine ⟨h.ambient,h.ambient,h.ambient.collect b (fun i => (s i).idempotent) ?_⟩
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply (h.scale inc (fun _ => 1) (fun z => b z.1 z.2) (h.field.one.liftFin n)
    ((h.ambient.liftFin n).entry Sigma.snd (Num.finIndex Γ n))).congr
  intro z
  rw [one_smul]
  rfl

omit [∀ i, IsScalarTower (ZMod (p i)) (K i) (C i)] in
theorem space : ScalarSpace Γ c (fun i => (s i).probes (b i)) := by
  refine ⟨h.field,h.ambient.width.congr (fun _ => (List.length_map _).symm),?_⟩
  intro β Δ e inc a v ha hv
  apply (h.scale inc a (fun i => (s (e i)).push (v i)) ha
    (hv.congr fun i => (s (e i)).measured _ _)).congr
  intro i
  rw [(s (e i)).back,(s (e i)).measured]

theorem coordinates :
    ScalarChart Γ c (fun i => (s i).probes (b i))
      (fun i => (s i).ordered (b i) (K i)) :=
  chart h.projection h.space

end Visible
end Multiplicity

end GI.LogSquared.FrameRAM
end
