module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Link
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Random access to the final ordered chief series
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}


variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (refines : Refines) (C : ∀ i, (M i).Chief) (settled : ∀ i, Settled (C i))

include h v refines settled

theorem count : Num Γ (fun i => (C i).n) := by
  let s := fun i => Fintype.card (P i)^2 + 1
  have hs : Num Γ s := ((h.degree.mul h.degree).add (Num.const Γ 1)).congr
    (fun i => by simp only [s,pow_two,(v i).size])
  let q := fun i k => node (M i) (C i).simple (C i).positive k
  let f := fun i => (⟨(C i).n,Nat.lt_succ_of_le (settled i).bound⟩ : Fin (s i))
  refine firstFin hs (p := fun i j => (q i j.val).group = ⊤) ?_ f
    (fun i => ((settled i).at_top _).mpr (le_refl _))
    (fun i j hj => mt ((settled i).at_top _).mp hj.not_ge)
  have hw := denominator (h.liftFin s) (fun z => v z.1) (fun z => (C z.1).simple)
    (fun z => (C z.1).positive) refines _ (Num.finIndex Γ s)
  exact atEnd (h.liftFin s) (fun z => v z.1) (fun z => q z.1 z.2.val) hw

theorem level (j : ∀ i, Fin ((C i).n + 1)) (hj : Num Γ (fun i => (j i).val)) :
    PermList Γ (fun i => ((C i).level (j i)).gens.map (u i)) := by
  apply Word.congr (denominator h v (fun i => (C i).simple) (fun i => (C i).positive)
    refines _ hj)
  intro i
  simp only [(settled i).data.1]

theorem seed (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => u i ((C i).seed (j i))) := by
  have hw := level h v refines C settled (fun i => (j i).castSucc) hj
  apply Word.congr (oneSeed h v (fun i => (C i).lower (j i)) hw
    (fun i => (((C i).step (j i)).strict.trans_le le_top).ne))
  intro i
  simp only [(settled i).data.2]

open GI.ChiefStep in
theorem isPerfect (j : ∀ i, Fin (C i).n) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => bit (Group.IsPerfect (sectionGroup ((C i).lower (j i)).group
      ((C i).upper (j i)).group))) := by
  have hl := level h v refines C settled (fun i => (j i).castSucc) hj
  have hu := level h v refines C settled (fun i => (j i).succ) (hj.add (Num.const Γ 1))
  apply (perfect h v (fun i => (C i).lower (j i)) hl (fun i => (C i).upper (j i)) hu).congr
  intro i
  exact congrArg bit (propext (((C i).lower (j i)).section_perfect (M i).domain
    ((C i).upper (j i)) (M i).gens (M i).generated))


end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
