module

public import GITheory.Vector.Source.Atoms.Formal
public import GITheory.Table.Subset.Basic
public import GITheory.Group.Sift.Schreier

@[expose] public section

/-!
# Ordered subset labels and their computed stabilizers

The orbit domain consists only of subsets of the four prescribed sizes.
The stabilizer list and the saved transporters therefore use the same
binomial bound as the coordinate labels.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [Fintype Ω] (B : Fin 4 → Finset Ω)

abbrev Label := ∀ i, ↥(Finset.univ.powersetCard (B i).card : Finset (Finset Ω))

def base : Label B :=
  fun i => ⟨B i,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩

def labels : RightAction (Perm Ω) (Label B) :=
  let a := Tables.Subset.action (RightAction.ofPerm (MonoidHom.id (Perm Ω)))
  { act := fun x g i => ⟨a.act (x i).val g,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,(Tables.Subset.card_act _ _ _).trans
        (Finset.mem_powersetCard.mp (x i).property).2⟩⟩
    act_one := fun x => funext fun i => Subtype.ext (a.act_one (x i).val)
    act_mul := fun x g h => funext fun i => Subtype.ext (a.act_mul (x i).val g h) }

theorem label_card :
    Fintype.card (Label B) = ∏ i, (Fintype.card Ω).choose (B i).card := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ]

theorem label_bound {h : ℕ}
    (hc : ∀ i, (Fintype.card Ω).choose (B i).card ≤ h ^ 32) :
    Fintype.card (Label B) ≤ h ^ 128 := by
  rw [label_card]
  have he := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hc i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul] at he
  exact he

theorem moved (g : Perm Ω) (i : Fin 4) (x : Ω) :
    x ∈ ((labels B).act (base B) g i).val ↔ g x ∈ B i := by
  change x ∈ (Tables.Subset.action (RightAction.ofPerm (MonoidHom.id (Perm Ω)))).act (B i) g ↔ _
  rw [Tables.Subset.mem_act]
  constructor
  · rintro ⟨y,hy,he⟩
    change g.symm y = x at he
    exact (g.symm_apply_eq.mp he) ▸ hy
  exact fun hx => ⟨g x,hx,g.symm_apply_apply x⟩

variable [DecidableEq Ω] (J : Subgroup (Perm Ω)) (s : List (Perm Ω))

theorem stabilizer_eq :
    J ⊓ (labels B).stabilizer (base B) = stabilizer B J := by
  ext g
  rw [Subgroup.mem_inf,RightAction.mem_stabilizer,mem_stabilizer]
  refine and_congr_right fun _ => ?_
  constructor
  · intro he i x
    rw [← moved,he]
    exact Iff.rfl
  intro he
  exact funext fun i => Subtype.ext (Finset.ext fun x => (moved B g i x).trans (he i x))

def generators := Sift.stabilizerList (labels B) (base B) s

theorem generators_eq (hs : listGroup s = J) : listGroup (generators B s) = stabilizer B J := by
  rw [generators,Sift.stabilizerList_correct,hs,stabilizer_eq]

theorem generators_length {h : ℕ}
    (hc : ∀ i, (Fintype.card Ω).choose (B i).card ≤ h ^ 32) :
    (generators B s).length ≤ h ^ 128 * (2 * s.length) :=
  (Sift.stabilizerList_length _ _ _).trans (Nat.mul_le_mul_right _ (label_bound B hc))

def reps := Sift.orbitReps (labels B) (base B) s

theorem reps_length {h : ℕ}
    (hc : ∀ i, (Fintype.card Ω).choose (B i).card ≤ h ^ 32) :
    (reps B s).length ≤ h ^ 128 :=
  (Sift.orbitReps_length _ _ _).trans (label_bound B hc)

def transporter (y : Label B) : Option (Perm Ω) :=
  (reps B s).find? fun g => decide ((labels B).act (base B) g = y)

theorem transporter_some (hs : listGroup s = J) (y : Label B) (g : Perm Ω)
    (hg : transporter B s y = some g) :
    g ∈ J ∧ (labels B).act (base B) g = y := by
  have he := List.find?_some hg
  exact ⟨hs ▸ Sift.orbitReps_inside (labels B) (base B) s g
    (List.mem_of_find?_eq_some hg),of_decide_eq_true he⟩

theorem transporter_none (hs : listGroup s = J) (y : Label B)
    (hy : transporter B s y = none) :
    ∀ g ∈ J, (labels B).act (base B) g ≠ y := by
  intro g hg he
  obtain ⟨u,hu,hu'⟩ := Sift.orbitReps_complete (labels B) (base B) s (hs.ge hg)
  exact List.find?_eq_none.mp hy u hu (decide_eq_true (hu'.trans he))

end GI.Vector.Source.Atoms
