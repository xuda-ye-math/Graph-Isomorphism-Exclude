module

public import GITheory.Bound.Intersection.WreathGenerators
public import GIReduce.Position.Equalizer.Anchor
public import GIMachine.First.Atom.Pointwise.Columns
public import GIMachine.First.Lift.Action
public import GIMachine.First.Quartic.LabelScheme.Schreier

@[expose] public section

/-!
# Anchor comparisons from the two blocks of a permutation

The paired orbit needs equality of both images. Filtering a branch
needs equality across the two blocks of just one representative.
Both operations use the same comparison on the original action.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Cyclic

open GI.Faithful GI.Position.Equalizer
open Formula First First.Affine.Chart First.Image

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {S Y : α → Type} [∀ a, Group (S a)]
    {ρ : ∀ a, RightAction (S a) (Y a)} {x : ∀ a, Y a}
    {u : ∀ a, S a →* Perm (n a)}

theorem blocks (g : ∀ a, S a × S a) (hn : Num Γ n)
    (hg : Scan.Table Γ (fun a => Wreath.square (u a) (g a))) :
    Scan.Table Γ (fun a => u a (g a).1) ∧ Scan.Table Γ (fun a => u a (g a).2) := by
  refine ⟨Atom.Pointwise.left_table (m := n) hn hg
    (fun a => Lift.left (u a (g a).1,u a (g a).2)),?_⟩
  apply Scan.table hn
  have idx := (hn.liftFin n).add (Num.finIndex Γ n)
  apply (((hg.liftFin n).apply (j := fun z => Fin.natAdd (n z.1) z.2) idx).sub
    (hn.liftFin n)).congr
  rintro ⟨a,i⟩
  change (Lift.block (n a) (n a) (u a (g a).1,u a (g a).2) (Fin.natAdd (n a) i)).val
    - n a = _
  rw [Lift.right,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem pair_matches (hn : Num Γ n) (hm : Seed.Matches Γ ρ x u) :
    Seed.Matches Γ (fun a => paired (ρ a)) (fun a => (x a,x a))
      (fun a => Wreath.square (u a)) := by
  intro β Δ e r hr g h hg hh
  obtain ⟨g₁,g₂⟩ := blocks (u := fun b => u (e b)) g (hn.pull e r hr) hg
  obtain ⟨h₁,h₂⟩ := blocks (u := fun b => u (e b)) h (hn.pull e r hr) hh
  have l := hm Δ e r hr (fun b => (g b).1) (fun b => (h b).1) g₁ h₁
  have r' := hm Δ e r hr (fun b => (g b).2) (fun b => (h b).2) g₂ h₂
  apply (bit_and l r').congr
  intro b
  apply congrArg bit
  exact (Prod.mk.injEq _ _ _ _).symm

theorem same_image (hn : Num Γ n) (hm : Seed.Matches Γ ρ x u)
    (g : ∀ a, S a × S a)
    (hg : Scan.Table Γ (fun a => Wreath.square (u a) (g a))) :
    Num Γ (fun a => bit (sameImage (ρ a) (x a) (g a))) := by
  obtain ⟨l,r⟩ := blocks (u := u) g hn hg
  exact hm Γ id id (fun _ _ => rfl) (fun a => (g a).1) (fun a => (g a).2) l r

end GI.RAM.QuarticProjection.Cyclic
