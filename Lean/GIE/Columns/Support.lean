module

public import GIE.Columns.Roster
public import GIE.Backend.Space
public import GIMachine.Quartic.Elimination.Span

@[expose] public section

/-! # The input order numbers the distinct rows without a sorting convention -/

noncomputable section
namespace GIE.Columns

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.FiniteAlgebra GIE.Transport GIE.Wire

variable {α : Type} {Γ : Context α} {n m u p : α → ℕ}

structure Support (u : ℕ) where
  names : List (Name u)
  nodup : names.Nodup

namespace Support

variable {v : ℕ} (A : Support v)

def family := A.names.toFinset

theorem card : A.family.card = A.names.length := List.toFinset_card_of_nodup A.nodup

def index : Fin A.names.length ≃ A.family :=
  Equiv.ofBijective (fun i => ⟨A.names.get i,List.mem_toFinset.mpr (List.get_mem _ i)⟩)
    ⟨fun _ _ e => A.nodup.get_inj_iff.mp (congrArg Subtype.val e),by
      rintro ⟨s,hs⟩
      obtain ⟨j,e⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hs)
      exact ⟨j,Subtype.ext e⟩⟩

theorem entry_eq (K : Type) [Field K] (s : Name v) :
    entry K A.family s = ∑ i, indicator K s (A.names.get i) := by
  rw [entry,← Finset.sum_attach]
  exact (Fintype.sum_equiv A.index _ _ (fun _ => rfl)).symm

def space (K : Type) [Field K] : Space K (A.family → K) := Space.functions A.index.symm

theorem test (K : Type) [Field K] (s : Name v) (i : Fin A.names.length) :
    (A.space K).basis.coord i (values K A.family s) = indicator K s (A.names.get i) := by
  erw [Space.coord]
  rfl

end Support

abbrev Listed (Γ : Context α) {u : α → ℕ} (a : ∀ i, Support (u i)) :=
  Written Γ (fun i => (a i).names)

variable [∀ i, Fact (p i).Prime] {A : ∀ i, Support (u i)}
  {s : ∀ i, Name (u i)}

theorem moment_entry (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A)
    (hs : SetWord Γ s) :
    Coeff Γ (fun i => entry (ZMod (p i)) (A i).family (s i)) := by
  let m := fun i => (A i).names.length
  exact (Coeff.sum (x := fun i j => indicator (ZMod (p i)) (s i) ((A i).names.get j))
    hp ha.count (evaluate_one (hp.liftFin m) (hu.liftFin m) (hs.liftFin m)
      (read_entries ha))).congr fun i => ((A i).entry_eq _ _).symm

theorem value_word (hp : Num Γ p) (hu : Num Γ u) (ha : Listed Γ A)
    (hs : SetWord Γ s) :
    Word Γ (fun i => Elimination.row ((A i).space (ZMod (p i))).coords.tests
      (values (ZMod (p i)) (A i).family (s i))) := by
  let m := fun i => ((A i).space (ZMod (p i))).coords.tests.length
  have eq (i) : m i = (A i).names.length := Space.width _
  let j := fun z : Σ i, Fin (m i) => Fin.cast (eq z.1) z.2
  have b := read_entry (ha.liftFin m) (j := j) (Num.finIndex Γ m)
  have e := evaluate_one (hp.liftFin m) (hu.liftFin m) (hs.liftFin m) b
  refine Coeff.write_vector (cs := fun i => ((A i).space (ZMod (p i))).coords.tests)
    (v := fun i c => c (values (ZMod (p i)) (A i).family (s i)))
    (ha.count.congr fun i => (eq i).symm) (e.congr ?_)
  intro z
  rw [← (A z.1).test (ZMod (p z.1)) _ (j z)]
  congr 1
  simp [Space.coords,Coordinates.fromBasis,j,Support.space,Space.functions]
  rfl

end GIE.Columns
