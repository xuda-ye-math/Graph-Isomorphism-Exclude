module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Labels

@[expose] public section

/-!
# The distinguished slot and the copied owner column
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Numbering

theorem prefixed {α : Type} {Γ : Formula.Context α} {n m k : α → ℕ}
    (r : ∀ i, Fin (m i) → Fin (k i)) (f : ∀ i, Fin (n i + m i) → ℕ)
    (hn : Num Γ n) (hr : Word Γ (fun i => indices (r i)))
    (hl : ∀ i j, f i (Fin.castAdd (m i) j) = 0)
    (ht : ∀ i j, f i (Fin.natAdd (n i) j) = (r i j).val+1) :
    Word Γ (fun i => Codec.nat.list.put (List.ofFn (f i))) := by
  let l := fun i => n i + m i
  have hi := Num.finIndex Γ l
  have hd := hn.liftFin l
  have one := Num.const (Γ.bindFin l) 1
  have right := ((hr.liftFin l).field ((hi.sub hd).add one)).add one
  apply Word.vector (hn.add (size r hr)) (f := f)
  apply (hi.iteLt hd (Num.const _ 0) right).congr
  rintro ⟨i,j⟩
  obtain ⟨t,rfl⟩ := (finSumFinEquiv (m := n i) (n := m i)).surjective j
  cases t with
  | inl a =>
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd,hl]
    exact ite_eq_left a.isLt
  | inr a =>
    simp only [finSumFinEquiv_apply_right,Fin.val_natAdd,ht,
      ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (n i) a.val)),
      Nat.add_sub_cancel_left,indices,field_vector]

end Numbering

namespace Source

variable (s : Source) (b : s.Probe)

abbrev width := s.x.F.degree + s.carriers.length

def owner (j : Fin s.width) := Jobs.slot (s.direct b) ((s.layout b).owner j)

theorem owner_left (j : Fin s.x.F.degree) : s.owner b (Fin.castAdd s.carriers.length j) = 0 := by
  change Jobs.slot (s.direct b) (Ownership.owner s.blocks (s.blocks (.inl j))) = _
  exact congrArg (Jobs.slot (s.direct b)) (Ownership.owner_left (D := s.D.Site) s.blocks j)

theorem owner_right (j : s.Position) :
    s.owner b (Fin.natAdd s.x.F.degree j) = (s.tag j).val+1 := by
  have he : Fin.natAdd s.x.F.degree j = s.blocks (.inr (s.place.symm j)) := by
    change _ = Fin.natAdd _ (s.place (s.place.symm j))
    rw [Equiv.apply_symm_apply]
  rw [owner,he,tag,s.place_get]
  change Jobs.slot (s.direct b)
    (Ownership.owner s.blocks (s.blocks (.inr (s.place.symm j)))) = _
  exact congrArg (Jobs.slot (s.direct b))
    (Ownership.owner_right (D := s.D.Site) s.blocks (s.place.symm j).1 (s.place.symm j).2)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem owners (b : ∀ i, (u i).Probe) :
    Word Γ (fun i => Codec.nat.list.put (List.ofFn ((u i).owner (b i)))) :=
  Numbering.prefixed (fun i => (u i).tag) (fun i => (u i).owner (b i))
    h.degree h.tags (fun i => (u i).owner_left (b i)) (fun i => (u i).owner_right (b i))

theorem headerSlots (b : ∀ i, (u i).Probe) :
    Word Γ (fun i => Codec.nat.list.put (((u i).direct (b i)).rows.map fun a =>
      Jobs.slot ((u i).direct (b i)) (some a))) :=
  Word.congr (Scan.Table.identity h.count) fun i => (u i).slot_header (b i)

theorem width : Num Γ (fun i => (u i).width) := h.degree.add h.copiedSize

theorem gammaCount : Num Γ (fun i => (u i).gamma.length) :=
  Atom.Probe.count (l := fun i => (u i).gamma) (f := fun i => ⇑(Jobs.cover (u i).N)) h.gamma

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
