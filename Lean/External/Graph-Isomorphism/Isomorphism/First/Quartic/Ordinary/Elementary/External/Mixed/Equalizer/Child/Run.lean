module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Convert

@[expose] public section

/-!
# Transport at a mixed child

The actual cut group is already projected into the retained
complement. Its ambient inclusion is the composition of the child
map with identity extension. This identity permits transfer in
both directions without a section of the original cut kernel.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

open GI.Position.Batches.Mixed (Presentation Node)

universe v s t

section

variable {G X P L : Type} {ι : Type v} [Group G] [Fintype X] [DecidableEq X]
    [DecidableEq ι] [Group L] {A : GI.Position.Batches.Mixed.Layout G X ι}
    {η : L →* A.ambient} {k b : ℕ}
    (R : Presentation A η P k) (v : P ≃ Fin b)

open WreathAction

variable
    (p : Tables.Roster ((subsets A.action).comap η)) (j : p.Index)

namespace Child

abbrev parent := (ambient R v).comp (A.included (p.atRow j))

abbrev projected :=
  (ambient R v).comp ((A.complement (p.atRow j)).subtype.comp (A.projection η p j))

theorem parent_comp :
    (parent R v p j).comp (A.childMap η p j) = projected R v p j := by
  apply MonoidHom.ext
  intro g
  change ambient R v ((A.complement (p.atRow j)).subtype
    ((A.retainedEquiv (p.atRow j)).symm (A.childMap η p j g))) = _
  rw [A.childMap_apply]
  rfl

end Child

end

variable {α β : Type} {Γ : Formula.Context α} {G X L P : α → Type} {ι : α → Type v}
    [∀ i, Group (G i)] [∀ i, Group (L i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, DecidableEq (ι i)] {k b : α → ℕ}
    {A : ∀ i, GI.Position.Batches.Mixed.Layout (G i) (X i) (ι i)}
    {η : ∀ i, L i →* (A i).ambient}
    {R : ∀ i, Presentation (A i) (η i) (P i) (k i)}
    {v : ∀ i, P i ≃ Fin (b i)}

open WreathAction

variable [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, DecidableEq (G i)]
    [∀ i, Finite (L i)] (h : Exposed Γ R v)
    (p : ∀ i, Tables.Roster ((subsets (A i).action).comap (η i))) (j : ∀ i, (p i).Index)
    (bits : Word Γ (fun i => Child.retained (R i) (p i) (j i)))

namespace Exposed

include h bits

theorem descend :
    Convert Γ (fun i => Child.parent (R i) (v i) (p i) (j i))
      (fun i => ambient ((R i).child (p i) (j i)) (v i)) := by
  refine ⟨h.degree,?_⟩
  intro β Δ e r he g hg
  exact (h.pull e r he).down (fun z => p (e z)) (fun z => j (e z)) (bits.pull e r he) g hg

theorem ascend :
    Convert Γ (fun i => ambient ((R i).child (p i) (j i)) (v i))
      (fun i => Child.parent (R i) (v i) (p i) (j i)) := by
  refine ⟨(h.child p j bits).degree,?_⟩
  intro β Δ e r he g hg
  exact (h.pull e r he).up (fun z => p (e z)) (fun z => j (e z)) (bits.pull e r he) g hg

theorem descendActual :
    Convert Γ (fun i => Child.projected (R i) (v i) (p i) (j i))
      (fun i => actual ((R i).child (p i) (j i)) (v i)) := by
  have hw := (h.descend p j bits).comp (fun i => (A i).childMap (η i) (p i) (j i))
  simp only [Child.parent_comp] at hw
  exact hw

theorem ascendActual :
    Convert Γ (fun i => actual ((R i).child (p i) (j i)) (v i))
      (fun i => Child.projected (R i) (v i) (p i) (j i)) := by
  have hw := (h.ascend p j bits).comp (fun i => (A i).childMap (η i) (p i) (j i))
  simp only [Child.parent_comp] at hw
  exact hw

end Exposed
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

