module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Source

@[expose] public section

/-!
# Moving the local presentation under bounded iterators
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}

def here (Γ : Formula.Context α) : Inclusion Γ Γ id := ⟨id, fun _ _ => rfl⟩

def under (Γ : Formula.Context α) (n : α → ℕ) :
    Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩

def chain {γ : Type} {Θ : Formula.Context γ} {f : γ → β}
    (a : Inclusion Γ Δ e) (b : Inclusion Δ Θ f) : Inclusion Γ Θ (e ∘ f) :=
  ⟨b.port ∘ a.port,fun i z => (b.value (a.port i) z).trans (a.value i (f z))⟩

theorem Access.weaken (h : Access Γ x) (inc : Inclusion Γ Δ e) :
    Access Δ (x ∘ e) where
  count := h.count.weaken inc
  copies i := h.copies (e i)
  same j := h.same (chain inc j)
  length j := h.length (chain inc j)
  unit j := h.unit (chain inc j)
  multiply j := h.multiply (chain inc j)

theorem Motion.weaken {g : ∀ i, (x i).Y.ambient} (h : Motion Γ x g) (inc : Inclusion Γ Δ e) :
    Motion Δ (x ∘ e) (fun i => g (e i)) where
  outer j := h.outer (chain inc j)
  base j := h.base (chain inc j)

theorem Source.weaken (h : Source Γ x) (inc : Inclusion Γ Δ e) :
    Source Δ (x ∘ e) where
  toAccess := h.toAccess.weaken inc
  plain i := h.plain (e i)
  generators i := h.generators (e i)
  number := h.number.weaken inc
  move j := h.move (chain inc j)

theorem Access.size (h : Access Γ x) : Num Γ (fun i => (x i).size) :=
  h.count.congr fun i => Ordered.length (x i).R.positionsDomain

theorem allSites :
    Site (Γ.bindFin fun i => (x i).D.positions.length) (x ∘ Sigma.fst)
      (fun z => (x z.1).D.positions.get z.2) :=
  ⟨Sigma.snd,Num.finIndex Γ _,fun _ => rfl⟩

theorem allSlots :
    Site (Γ.bindFin fun i => (x i).size) (x ∘ Sigma.fst) (fun z => (x z.1).slot z.2) :=
  ⟨fun z => Fin.cast (Ordered.length (x z.1).R.positionsDomain).symm z.2,
    Num.finIndex Γ _,fun _ => rfl⟩

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
