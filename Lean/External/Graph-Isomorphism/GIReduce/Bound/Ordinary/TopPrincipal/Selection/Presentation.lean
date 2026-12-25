module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Roster
public import GITheory.Vector.Source.Atoms.Labels
public import GIReduce.Algebra.Finite.Affine.Add

@[expose] public section

/-!
# A small-slot roster directly from the original generators

A Schreier calculation on the ordered subsets produces the stabilizer
generators. Their formal image is then numbered by a regular orbit.
The two lists use only the label bound and the local order bound.
-/

namespace GI.Vector.Source.Atoms

open Equiv GI.FiniteAlgebra.Transport
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) (s : List (Perm Ω)) (hs : listGroup s = J)

def members : List (stabilizer B J) :=
  asMembers _ (generators B s) (generators_eq B J s hs)

theorem members_top : listGroup (members B J s hs) = ⊤ := asMembers_generated _ _ _

theorem members_length {h : ℕ} (hc : ∀ i, (Fintype.card Ω).choose (B i).card ≤ h ^ 32) :
    (members B J s hs).length ≤ h ^ 128 * (2 * s.length) := by
  rw [members,asMembers,List.length_map,List.length_attach]
  exact generators_length B s hc

def formalGens : List (formal B J) := (members B J s hs).map (toFormal B J)

theorem formalGens_top : listGroup (formalGens B J s hs) = ⊤ := by
  rw [formalGens,listGroup_map,members_top,Subgroup.map_top_of_surjective _
    (toFormal_surjective B J)]

def localList : List (formal B J) := cappedRoster B J (members B J s hs)

theorem localList_full (g : formal B J) : g ∈ localList B J s hs :=
  cappedRoster_full B J _ (members_top B J s hs) g

theorem localList_nodup : (localList B J s hs).Nodup :=
  roster_nodup B J _ _

theorem localList_card : (localList B J s hs).length = Nat.card (formal B J) :=
  roster_length B J _ (members_top B J s hs) _ (order B J)

theorem localList_length {d m : ℕ}
    (h : 2 ^ (letters B).card ≤ (adaptive d m).d + 2) :
    (localList B J s hs).length ≤ 2 ^ (100000 * (adaptive d m).r ^ 2) :=
  cappedRoster_length B J _ (members_top B J s hs) h

end GI.Vector.Source.Atoms
