module

public import GIMachine.Quartic.Affine.Principal.Wire
public import GIMachine.Quartic.Affine.Advance.Cover
public import GIMachine.Quartic.Affine.Induced.Route
public import GIReduce.Vector.Affine.Induced.Match

@[expose] public section

/-!
# Unpacking a chain of restrictions

Both the action on the original row set and the final quotient
are read on the same ordered base. All fields remain available
when duplicating a record for another row or another generator.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Induced

open Formula Image GI.Faithful GI.Vector.Affine GI.Position.Batches
open GI.RAM.Quartic GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    {a R : α → ℕ} {C : ∀ i, (M i).Chain (a i) (R i)}

open GI.RAM.Quartic.Aligned.Common

structure ChainData (Γ : Context α) (u : ∀ i, (M i).G →* Perm (m i))
    (C : ∀ i, (M i).Chain (a i) (R i)) : Prop where
  recorded : Principal.Recorded Γ u (fun i => (C i).last)
  packed : Principal.Packed Γ (M := fun i => (C i).last.child)
    (fun i => (u i).comp (C i).last.embed) (fun i => (C i).packed)

namespace ChainData

theorem read (h : Word Γ (fun i => Principal.chainCode (u i) (C i))) : ChainData Γ u C := by
  unfold Principal.chainCode at h
  obtain ⟨hr,hp⟩ := Fields.split h
  exact ⟨Principal.Recorded.read hr,Principal.Packed.read hp⟩

theorem write (k : ChainData Γ u C) :
    Word Γ (fun i => Principal.chainCode (u i) (C i)) :=
  (Fields.frame_word k.recorded.write).append k.packed.write

theorem pull (k : ChainData Γ u C) {β : Type} {Δ : Context β}
    (e : β → α) (q : Γ.Key → Δ.Key) (hq : ∀ i z, Δ.val (q i) z = Γ.val i (e z)) :
    ChainData Δ (M := fun z => M (e z))
      (fun z => u (e z)) (fun z => C (e z)) :=
  ⟨k.recorded.pull e q hq,k.packed.pull e q hq⟩

theorem liftFin (k : ChainData Γ u C) (n : α → ℕ) :
    ChainData (Γ.bindFin n) (M := fun z => M z.1)
      (fun z => u z.1) (fun z => C z.1) :=
  k.pull Sigma.fst some (fun _ _ => rfl)

theorem width (k : ChainData Γ u C) (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i)) :
    Num Γ (fun i => (C i).width) :=
  let q := count h v k.recorded
  q.add (q.mul k.packed.size)

end ChainData
end GI.RAM.First.Quartic.Inflation.Affine.Induced
