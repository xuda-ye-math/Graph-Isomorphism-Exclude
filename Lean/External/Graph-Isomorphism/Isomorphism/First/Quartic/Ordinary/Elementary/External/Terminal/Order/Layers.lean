module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Survey
public import GIMachine.Quartic.Affine.Scalars.Slot
public import GIMachine.First.Quartic.LabelScheme.Roster
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.LayerOrder

@[expose] public section

/-!
# Reading the two layer lists from the actual chief survey

A position moves to the perfect list precisely when its section is
perfect and its slot dimension is at least two. Membership in either
list and the original position of every retained entry are accessible.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates.Decompose.Effective LabelScheme

variable {α : Type} {Γ : Context α} {n : α → ℕ}

theorem sublist (q : ∀ i, Fin (n i) → Prop) (hn : Num Γ n)
    (hm : Num (Γ.bindFin n) (fun z => bit (q z.1 z.2))) :
    Word Γ (fun i => Codec.nat.list.put ((Sublist.orderOf (q i)).map fun j => j.val.val)) := by
  have hl : SetWord Γ (fun i => Sublist.mask (q i)) :=
    SetWord.make hn (hm.congr fun z => by rw [Sublist.marked])
  apply Word.congr hl
  intro i
  rw [roster,← Sublist.values,List.map_map]
  rfl

theorem position {X : α → Type} (l : ∀ i, List (X i)) (f : ∀ i, X i → ℕ)
    (hl : Word Γ (fun i => Codec.nat.list.put ((l i).map (f i))))
    {k : ∀ i, Fin (l i).length} (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => f i ((l i).get (k i))) := by
  apply (Restrict.get_num (xs := fun i => (l i).map (f i)) (i := fun i =>
    ⟨(k i).val,by rw [List.length_map];exact (k i).isLt⟩) hl hk).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map]

variable {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}
    {C : ∀ i, (M i).Chief}

structure Layers (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (x : ∀ i, Job (M i)) (C : ∀ i, (M i).Chief) where
  data : Data Γ u x
  view : ∀ i, Descent.View (M i) (u i)
  survey : Survey Γ u C

namespace Layers

variable (h : Layers Γ u x C)

include h

def weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Layers Δ (M := fun z => M (e z)) (fun z => u (e z)) (fun z => x (e z))
      (fun z => C (e z)) :=
  ⟨h.data.pull e inc.port inc.value,fun z => h.view (e z),h.survey.pull e inc.port inc.value⟩

def liftFin (k : α → ℕ) :
    Layers (Γ.bindFin k) (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1)
      (fun z => C z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem dimension (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => (C i).nativeDim (j i)) :=
  h.data.slotSize h.view C j (h.survey.level (fun i => (j i).castSucc) hj)
    (h.survey.level (fun i => (j i).succ) (hj.add (Num.const Γ 1)))

theorem moving (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit ((C i).moving (j i))) := by
  have ge : Num Γ (fun i => bit (2 ≤ (C i).nativeDim (j i))) := by
    apply ((Num.const Γ 2).iteLe (h.dimension j hj) (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  exact bit_and ge (h.survey.isPerfect j hj)

theorem factors : Word Γ (fun i => Codec.nat.list.put ((C i).factorSlots.map
    fun j => j.val.val)) := by
  let l := fun i => (C i).n
  exact sublist (fun i => (C i).moving) h.survey.length
    ((h.liftFin l).moving Sigma.snd (Num.finIndex Γ l))

theorem others : Word Γ (fun i => Codec.nat.list.put ((C i).lineSlots.map
    fun j => j.val.val)) := by
  let l := fun i => (C i).n
  exact sublist (fun i j => ¬ (C i).moving j) h.survey.length
    (bit_not ((h.liftFin l).moving Sigma.snd (Num.finIndex Γ l)))

end Layers
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
