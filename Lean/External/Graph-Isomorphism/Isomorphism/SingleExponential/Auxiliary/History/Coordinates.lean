module

public import Isomorphism.SingleExponential.Auxiliary.History.Packet

@[expose] public section

/-!
# The regular representation in prime coordinates

Evaluation on the original source embeds the common algebra into the
ambient vector space. Its chosen basis has exactly the cyclic basis as
its image. The same ordered rows describe the opposite representation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job
open GI.Auxiliary.Common GI.Auxiliary.Common.Regular

section

variable {α : Type} {Γ : Formula.Context α} {p m n : α → ℕ} [∀ i, Fact (p i).Prime]
    {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
    (D : ∀ i, GI.Auxiliary.Common.Data (ZMod (p i)) (V i))
    {b : ∀ i, Basis (Fin (n i)) (ZMod (p i)) (V i)}
    {a : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (D i).D}

private theorem evaluation (h : Correction Γ b a)
    (hx : Word Γ (fun i => vector (b i) (D i).x)) :
    BasisRAM.Map Γ (fun i => ((D i).basis (a i) (b i)).2) b (fun i => (D i).read) := by
  have hu := h.space.embedded (fun i => (D i).U) _
    (fun i => Side.rows_space (a i) (D i).x) (h.cyclic _ hx)
  refine ⟨⟨h.space.prime,hu.source.size⟩,h.space,hu.images.congr ?_⟩
  intro i
  rw [columns_eq,columns_eq]
  apply congrArg (matrix (b i))
  apply List.map_congr_left
  intro j _
  simp only [GI.Auxiliary.Common.Data.basis]
  exact ((D i).decode (a i) (b i) _).symm

variable {M : α → Type} [∀ i, Ring (M i)] [∀ i, Algebra (ZMod (p i)) (M i)]
    (R : ∀ i, Regular (ZMod (p i)) (V i) (M i))
    {c : ∀ i, Basis (Fin (m i)) (ZMod (p i)) (M i)}

private theorem opposite (u : BasisRAM.Map Γ c b (fun i => (R i).read)) :
    BasisRAM.Map Γ (fun i => (c i).map (opLinearEquiv (ZMod (p i)))) b
      (fun i => (R i).flip.read) := by
  refine ⟨⟨u.source.prime,u.source.size⟩,u.target,u.images.congr ?_⟩
  intro i
  rw [columns_eq,columns_eq]
  apply congrArg (matrix (b i))
  apply List.map_congr_left
  intro j _
  rw [Basis.map_apply]
  rfl

end

namespace Visible

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {t : ∀ i, (w i).Prepared} (h : Visible Γ w t)
include h

theorem read : BasisRAM.Map Γ (fun i => (t i).first.common)
    (fun i => (w i).j.b) (fun i => (t i).model.read) :=
  evaluation (fun i => (t i).common.data) h.common.live.first h.route.input.source

theorem other : BasisRAM.Map Γ (fun i => (t i).second.common)
    (fun i => (w i).j.b) (fun i => (t i).model.flip.read) :=
  opposite (fun i => (t i).model) h.read

theorem rank : Num Γ (fun i => (t i).initialRank) :=
  h.read.source.size

theorem capacity : Num Γ (fun i => (t i).capacity) := by
  have b := h.route.board
  have m := h.rank.add (b.count.add b.flip.count)
  have a := Elimination.capacity_num b.space.prime m h.rank
  have c := (h.rank.add (Num.const _ 1)).add (h.rank.mul b.space.prime)
  exact (((Num.const _ 7).mul a).add ((Num.const _ 2).mul c)).add (Num.const _ 4)

end Visible

end GI.RAM.Auxiliary.SingleExponential.Double.Site.Prepared
