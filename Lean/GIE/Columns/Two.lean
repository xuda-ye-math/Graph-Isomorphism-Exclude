module

public import GIE.Columns.Units
public import GIE.Columns.Packet

@[expose] public section

/-! # The base vector and the induced permutation of its coordinates -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

variable {A : ∀ i, Support (u i)} {g : ∀ i, Equiv.Perm (Fin (u i))}

theorem first_moved {a b : ∀ i, Option (Fin (u i))} (hu : Num Γ u) (hg : Scan.Table Γ g)
    (ha : Num Γ (fun i => ((finSuccEquiv (u i)).symm (a i)).val))
    (hb : Num Γ (fun i => ((finSuccEquiv (u i)).symm (b i)).val)) :
    Num Γ (fun i => bit (Option.map (g i) (a i) = b i)) := by
  have x := push_word hu hg (first_name (t := a) hu ha)
  have y := first_name (t := b) hu hb
  apply (bit_and (sub hu x y) (sub hu y x)).congr
  intro i
  apply congrArg bit
  rw [← Finset.Subset.antisymm_iff]
  cases a i <;> cases b i <;> simp [Transport.first,push]

variable [∀ i, Fact (p i).Prime]

theorem pair_word (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A) :
    Word Γ (fun i => Elimination.row (two (ZMod (p i)) (u i)).coords.tests
      (pairVector (ZMod (p i)) (A i).family)) := by
  let k i := (u i+1)*(u i+1)
  have r := hu.add (Num.const Γ 1)
  have d := pair_digits (x := @Sigma.snd α (fun i => Fin (k i))) (hu.liftFin k) (Num.finIndex Γ k)
  let f := fun z : Σ i, Fin (k i) => (pairIndex (u z.1)).symm z.2
  have a := first_name (t := fun z => (f z).1) (hu.liftFin k) d.1
  have b := first_name (t := fun z => (f z).2) (hu.liftFin k) d.2
  have e := moment_entry (Γ := Γ.bindFin k) (p := fun z => p z.1) (A := fun z => A z.1) (hp.liftFin k) (hu.liftFin k)
    (ha.liftFin k) (join (hu.liftFin k) a b)
  exact write_row (p := p) (V := fun i => Transport.Pairs (Fin (u i)) → ZMod (p i))
    (fun i => two (ZMod (p i)) (u i)) (fun i => pairVector (ZMod (p i)) (A i).family) (r.mul r) e

theorem pair_image {G : α → Type} [∀ i, Group (G i)]
    (ρ : ∀ i, G i →* Equiv.Perm (Fin (u i))) (a : ∀ i, G i)
    (hp : Num Γ p) (hu : Num Γ u) (hg : Scan.Table Γ (fun i => ρ i (a i))) :
    Word Γ (fun i => Elimination.rows (two (ZMod (p i)) (u i)).coords.tests
      ((two (ZMod (p i)) (u i)).coords.gens.map ((pairAction (ZMod (p i)) (ρ i)).act (a i)))) := by
  let k i := (u i+1)*(u i+1)
  let b := fun z : Σ i, Fin (k i) => k z.1
  let Δ := (Γ.bindFin k).bindFin b
  let j := fun z : Σ y, Fin (b y) => (pairIndex (u z.1.1)).symm z.2
  let l := fun z : Σ y, Fin (b y) => (pairIndex (u z.1.1)).symm z.1.2
  have r := hu.add (Num.const Γ 1)
  have s := (hu.liftFin k).liftFin b
  have w := (hg.liftFin k).liftFin b
  have x := pair_digits (x := Sigma.snd) s (Num.finIndex (Γ.bindFin k) b)
  have y := pair_digits (x := fun z => z.1.2) s ((Num.finIndex Γ k).liftFin b)
  have f := first_moved (a := fun z => (j z).1) (b := fun z => (l z).1) s w x.1 y.1
  have t := first_moved (a := fun z => (j z).2) (b := fun z => (l z).2) s w x.2 y.2
  have z := Coeff.iteEq (bit_and f t) (Num.const Δ 1)
    (Coeff.one ((hp.liftFin k).liftFin b)) (Coeff.zero Δ _)
  apply image_word (p := p) (V := fun i => Transport.Pairs (Fin (u i)) → ZMod (p i))
    (fun i => two (ZMod (p i)) (u i)) (fun i => (pairAction (ZMod (p i)) (ρ i)).act (a i)) (r.mul r)
  refine Coeff.congr z ?_
  intro i
  erw [pair_unit]
  simp only [bit_eq,Prod.ext_iff,pairMap,j,l]

end GIE.Columns
