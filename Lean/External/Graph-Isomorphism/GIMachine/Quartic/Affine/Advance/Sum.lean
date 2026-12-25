module

public import GIMachine.Quartic.Affine.Advance.Bundle
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# Ordered sums of permutation rows
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine
open GI.RAM.Quartic.Aligned.Common

namespace SumRows

section

variable {n m : ℕ} (x : Perm n) (y : Perm m)

def disjoint : Perm (n+m) := finSumFinEquiv.permCongr (Equiv.sumCongr x y)

theorem left (i : Fin n) :
    disjoint x y (Fin.castAdd m i) = Fin.castAdd m (x i) := by
  rw [← finSumFinEquiv_apply_left,disjoint,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact finSumFinEquiv_apply_left _

theorem right (i : Fin m) :
    disjoint x y (Fin.natAdd n i) = Fin.natAdd n (y i) := by
  rw [← finSumFinEquiv_apply_right,disjoint,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  exact finSumFinEquiv_apply_right _

end

theorem sum_reading {G : Type} [Group G] (A B : Payload G)
    {g : G} (ha : g ∈ A.support) (hb : g ∈ B.support) :
    reading (A.sum B) g = disjoint (reading A g) (reading B g) := by
  rw [reading_inside (A.sum B) (show g ∈ (A.sum B).support from ⟨ha,hb⟩),
    reading_inside A ha,reading_inside B hb]
  change BundleCode.perm (A.letters.sum B.letters)
    ((A.letters.split B.letters).symm (A.read ⟨g,ha⟩,B.read ⟨g,hb⟩)) = _
  apply Equiv.ext
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := A.letters.count) (n := B.letters.count)).surjective i
  cases j with
  | inl j => erw [finSumFinEquiv_apply_left,BundleCode.left,left]
  | inr j => erw [finSumFinEquiv_apply_right,BundleCode.right,right]

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
    {I : α → Type} (l : ∀ i, List (I i)) (f : ∀ i, I i → Perm (n i))
    (g : ∀ i, I i → Perm (m i))

theorem join (hn : Num Γ n) (hm : Num Γ m)
    (hf : PermList Γ (fun i => (l i).map (f i))) (hg : PermList Γ (fun i => (l i).map (g i))) :
    PermList Γ (fun i => (l i).map fun x => disjoint (f i x) (g i x)) :=
  Atom.Pointwise.join_list l f (fun i x => disjoint (f i x) (g i x)) g hn hm hf hg
    (fun _ _ => left _ _) (fun _ _ => right _ _)

theorem ones (hn : Num Γ n) (hl : Num Γ (fun i => (l i).length)) :
    PermList Γ (fun i => (l i).map fun _ => (1 : Perm (n i))) :=
  Atom.Probe.mapTables (l := l) (fun i _ => (1 : Perm (n i))) hl
    (Scan.Table.identity (hn.liftFin _))

theorem direct {G : α → Type} [∀ i, Group (G i)]
    (s : ∀ i, List (G i)) (p : ∀ i, G i →* Perm (n i)) (q : ∀ i, G i →* Perm (m i))
    (hn : Num Γ n) (hm : Num Γ m)
    (hp : PermList Γ (fun i => (s i).map (p i))) (hq : PermList Γ (fun i => (s i).map (q i))) :
    PermList Γ (fun i => (s i).map (Frame.direct (p i) (q i))) :=
  join s (fun i => p i) (fun i => q i) hn hm hp hq

end SumRows
end GI.RAM.First.Quartic.Inflation.Affine.Principal
