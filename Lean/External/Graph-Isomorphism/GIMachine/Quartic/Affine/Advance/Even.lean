module

public import GIMachine.Quartic.Affine.Advance.Color
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Extracting the retained rectangular block

A numbered wreath row starts with one point per block. On the even
subgroup the outer action is the identity. Removing this prefix and
subtracting its length leaves the numbered alternating projection.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace Retained

section

variable {q n : ℕ} (hn : 5 ≤ n)

private theorem inner (x : Fin q → alternatingGroup (Fin n)) (i : Fin q) (j : Fin n) :
    Wreath.numbered q (MonoidHom.id _) (evenBase _ _ x)
      (Fin.natAdd q (finProdFinEquiv (i,j))) =
      Fin.natAdd q (finProdFinEquiv (i,(x i).val j)) := by
  let e := Wreath.blockNumbering q n
  have hb (i : Fin q) (j : Fin n) : e (.inr (i,j)) = Fin.natAdd q (finProdFinEquiv (i,j)) :=
    finSumFinEquiv_apply_right _
  rw [← hb,← hb]
  change e ((Wreath.faithful _ (MonoidHom.id _)) (evenBase _ _ x)
    (e.symm (e (.inr (i,j))))) = _
  rw [e.symm_apply_apply]
  apply congrArg e
  change Sum.inr ((Wreath.action _ (RightAction.ofPerm (MonoidHom.id (Perm n)))).toPerm
    (evenBase _ _ x) (i,j)) = _
  rw [RightAction.toPerm_apply,← map_inv]
  change Sum.inr (α := Fin q)
    ((1 : Perm q)⁻¹ i, (((x i).val)⁻¹)⁻¹ j) = _
  rw [inv_one,Equiv.Perm.one_apply,inv_inv]

theorem position {G : Type} [Group G] (f : G →* Wreath (Perm n) (Fin q))
    (g : G) (h : g ∈ (Payload.even f hn).support) (i : Fin (q*n)) :
    Wreath.numbered q (MonoidHom.id _) (f g) (Fin.natAdd q i) =
      Fin.natAdd q (reading (Payload.even f hn) g i) := by
  let x : Fin q → alternatingGroup (Fin n) := (Payload.even f hn).read ⟨g,h⟩
  have he : evenBase _ _ x = f g := base_evenRead ⟨f g,h⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [← he,inner,reading_inside _ h]
  apply congrArg (Fin.natAdd q)
  exact (BundleCode.at_point (Bundle.rectangle q n hn) x a b).symm

end

variable {α : Type} {Γ : Context α} {q n : α → ℕ}

theorem colors (hn : Num Γ n) (hq : Num Γ q) (hl : ∀ i, 5 ≤ n i) :
    Word Γ (fun i => BundleCode.colors (Bundle.rectangle (q i) (n i) (hl i))) := by
  let N := fun i => q i * n i
  exact BundleCode.tabulate (n := N)
    (fun i j => ((Bundle.rectangle (q i) (n i) (hl i)).color j).val)
    (hq.mul hn) (Atom.Prime.divide (Num.finIndex Γ N) (hn.liftFin N))

theorem tail (hn : Num Γ n) (hq : Num Γ q)
    {σ : ∀ i, Perm (q i + q i * n i)} {τ : ∀ i, Perm (q i * n i)}
    (h : Scan.Table Γ σ) (he : ∀ i j, σ i (Fin.natAdd (q i) j) = Fin.natAdd (q i) (τ i j)) :
    Scan.Table Γ τ := by
  let N := fun i => q i * n i
  let k := hq.liftFin N
  apply Scan.table (hq.mul hn)
  have ht := (h.liftFin N).apply (j := fun z => Fin.natAdd (q z.1) z.2)
    (k.add (Num.finIndex Γ N))
  apply (ht.sub k).congr
  intro z
  rw [he,Fin.val_natAdd,Nat.add_sub_cancel_left]

end Retained
end GI.RAM.First.Quartic.Inflation.Affine.Principal
