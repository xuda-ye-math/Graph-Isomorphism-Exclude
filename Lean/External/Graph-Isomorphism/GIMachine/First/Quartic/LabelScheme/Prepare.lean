module

public import GIMachine.First.Quartic.LabelScheme.Matches
public import GIMachine.First.Quartic.LabelScheme.Names

@[expose] public section

/-!
# Computing the intermediate group at a cut

Restrict the common generators to a pointwise stabilizer, compressing
after each point, then form the join with the actors. The order used by
the loop is the order stored in the cut roster.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label GI.Tables.Fixed Formula Image
open GI.Faithful (Numbered)
open Affine.Chart

variable {α : Type} {Γ : Context α} {s d n : α → ℕ}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Scope (R i) (H i)}
    {M T : ∀ i, Subgroup (H i)}

variable {ρ : ∀ i, RightAction (H i) (Fin (n i))}

theorem Actions.stabilizer {P : ∀ i, Numbered (d i) (s i) (H i)}
    (a : Actions Γ P ρ) (l : ∀ i, List (H i)) (hl : Gen Γ P l)
    (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Gen Γ P (fun i => Fibers.compress (P i) (Sift.stabilizerList (ρ i) (x i) (l i))) := by
  have size : Num Γ (fun i => Fintype.card (Fin (n i))) :=
    a.degree.congr (fun i => (Fintype.card_fin _).symm)
  have hm : Seed.Matches Γ ρ x (fun i => (P i).action) := a.point x hx
  have hr := Seed.stages ρ x (fun i => (P i).action) l a.size size hl
    (fun _ => Sift.orbitReps_length _ _ _) hm
  apply Gen.compress _ a.size
  exact Schreier.list (ρ := ρ) (x := x) (f := fun i => (P i).action) hm a.size
    (fun i => Sift.orbitReps (ρ i) (x i) (l i)) hr l hl

theorem fix_snoc {J F : Type} [Group J] [Group F] {D p k : ℕ}
    {Q : Numbered D p J} (Y : Scope Q F) (τ : RightAction F (Fin k))
    (xs : List (Fin k)) (x : Fin k) (l : List F) :
    Name.fixPoints Y τ (xs ++ [x]) l =
      Fibers.compress Y.base (Sift.stabilizerList τ x (Name.fixPoints Y τ xs l)) := by
  induction xs generalizing l with
  | nil => rfl
  | cons y ys ih => exact ih _

theorem Actions.restrict (a : Actions Γ (fun i => (S i).base) ρ)
    {t : ∀ i, Name (T i)} (ht : Gen Γ (fun i => (S i).base) (fun i => (t i).gens))
    {B : ∀ i, Finset (Fin (n i))} (hb : SetWord Γ B) :
    Gen Γ (fun i => (S i).base) (fun i => ((t i).restrict (S i) (ρ i) (B i)).gens) := by
  let xs := fun i => (order (n i)).inside (B i)
  let k := fun i => (xs i).length
  let start := fun i => ((t i).shorten (S i)).gens
  let r := fun i j => Name.fixPoints (S i) (ρ i) ((xs i).take j) (start i)
  let w := fun i j => Restriction.perms (S i).base (r i j)
  let Δ := (Γ.bindFin k).adjoin (fun z => w z.1 z.2.val)
  have old : Gen Δ (fun z => (S z.1).base) (fun z => r z.1 z.2.val) := Word.input Δ none
  have act : Actions Δ (fun z => (S z.1).base) (fun z => ρ z.1) :=
    a.pull Sigma.fst (fun i => some (some i)) (fun _ _ => rfl)
  have idx : Num Δ (fun z => ((xs z.1).get z.2).val) :=
    ((hb.liftFin k).get Sigma.snd (Num.finIndex Γ k)).pull id some (fun _ _ => rfl)
  have step : Word Δ (fun z => w z.1 (z.2.val + 1)) := by
    apply Word.congr (act.stabilizer _ old (fun z => (xs z.1).get z.2) idx)
    intro z
    simp only [w,r,Restriction.perms,List.take_succ_eq_append_getElem z.2.isLt,fix_snoc,List.get_eq_getElem]
  have cap := Atom.Probe.space_num a.size
    ((a.size.mul a.size).congr (n := fun i => s i ^ 2) (fun i => (pow_two _).symm))
  apply Word.congr (Word.iterateFin (v := w) (ht.compress a.size) hb.length step cap ?_)
  · intro i
    simp only [w,r,xs,List.take_length]
    rfl
  · intro i j _
    apply Atom.Probe.list_size
    rw [List.length_map]
    exact Name.fixPoints_length _ _ _ _ (Name.shorten_length _ _)

end GI.RAM.First.Quartic.LabelScheme
