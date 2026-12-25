module

public import GIE.Backend.Acting
public import GITheory.Group.Sift
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-! # Candidate cosets of maps on a common ambient numbering -/

noncomputable section

namespace GIE
open GI Equiv

abbrev Maps (n : ℕ) := Perm (Fin n)

/-- An active candidate. Its representative maps target indices back to source indices. -/
structure Candidate (n t : ℕ) where
  z : GeneratorCoset (Maps n)
  small : GammaHat t (listGroup z.generators)

end GIE

namespace GIE.Candidate
open GI Equiv GI.FiniteAlgebra.Transport GI.RAM.First.Quartic.Inflation
variable {n t : ℕ}

abbrev Pool (n t : ℕ) := Option (Candidate n t)

def members (a : Pool n t) : Set (Maps n) := answers (a.map Candidate.z)

def word (a : Pool n t) := Solvable.reply (MonoidHom.id (Maps n)) (a.map Candidate.z)

def short (a : Pool n t) := ∀ c : Candidate n t, a = some c → c.z.generators.length ≤ n*n

def compress (a : Candidate n t) : Candidate n t where
  z := ⟨compressGenerators a.z.generators,a.z.rep⟩
  small := by rw [listGroup_compressGenerators]; exact a.small

theorem compress_short (a : Candidate n t) :
    a.compress.z.generators.length ≤ n*n := by
  simpa only [compress,Nat.card_fin] using compressGenerators_length
    (MonoidHom.id (Maps n)) Function.injective_id a.z.generators

theorem compress_eq (a : Candidate n t) : a.compress.z.solutions = a.z.solutions := by
  simp only [compress,GeneratorCoset.solutions,listGroup_compressGenerators]

def cut (a : Pool n t) := a.map compress

theorem cut_short (a : Pool n t) : short (cut a) := by
  intro c e
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp e
  exact compress_short _

theorem cut_eq (a : Pool n t) : members (cut a) = members a := by
  cases a with
  | none => rfl
  | some c => exact compress_eq c

def acting (a : Candidate n t) (ht : 5 ≤ t) : Acting (listGroup a.z.generators) n t where
  embedding := (listGroup a.z.generators).subtype
  faithful := Subgroup.subtype_injective _
  gens := asMembers _ _ rfl
  generated := asMembers_generated _ _ _
  small := a.small
  degree := ht

theorem generated (a : Candidate n t) (ht : 5 ≤ t) :
    (a.acting ht).gens.map (a.acting ht).embedding = a.z.generators := by
  change (asMembers (listGroup a.z.generators) a.z.generators rfl).map
    (listGroup a.z.generators).subtype = _
  rw [asMembers,List.map_map]
  exact (List.attach_map_val (l := a.z.generators) (f := id)).trans (List.map_id _)

theorem pulls {a : Candidate n t} {x : Maps n} (h : x ∈ a.z.solutions) :
    ∃ g : listGroup a.z.generators, g.val * a.z.rep = x :=
  ⟨⟨x*a.z.rep⁻¹,h⟩,inv_mul_cancel_right _ _⟩

end GIE.Candidate
