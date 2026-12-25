module

public import GITheory.Auxiliary.SingleExponential.Forest.Short
public import GIReduce.Auxiliary.SingleExponential.Forest.ShortMasks
public import GIReduce.Auxiliary.Normalization.Packet

@[expose] public section

/-!
# Ordered short generators and right cosets

Keep the candidate permutations in the image of the given representation.
Faithfulness identifies each survivor with one original group element.
Use the resulting generators for the subgroup membership test in the
bounded right coset search.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest.ShortList

open Equiv Normalization
open scoped Classical

variable {G : Type*} [Group G] {X : Type} [Fintype X] [DecidableEq X]
    (π : G →* Perm X) (hinj : Function.Injective π) (d : Tables.Subset.Domain X)

def accepted := (candidates d).filter fun g => decide (g ∈ π.range)

def short : List G :=
  ((accepted π d).attachWith (· ∈ π.range)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)).map (MonoidHom.ofInjective hinj).symm

theorem map_short : (short π hinj d).map π = accepted π d := by
  have inv : π ∘ (MonoidHom.ofInjective hinj).symm = (Subtype.val : π.range → Perm X) :=
    funext fun a => congrArg Subtype.val ((MonoidHom.ofInjective hinj).apply_symm_apply a)
  rw [short,List.map_map,inv,List.attachWith_map_subtype_val]

theorem mem_short (g : G) : g ∈ short π hinj d ↔ Short π g := by
  rw [← List.mem_map_of_injective hinj,map_short,accepted,List.mem_filter,candidate,
    decide_eq_true_eq,and_iff_left (show π g ∈ π.range from ⟨g,rfl⟩),Short]

theorem length_short : (short π hinj d).length ≤ 2 ^ (10 * Fintype.card X) := by
  rw [← List.length_map (f := π),map_short]
  exact (List.length_filter_le _ _).trans (candidate_count d)

theorem generated_short : listGroup (short π hinj d) = shortGroup π := by
  unfold listGroup shortGroup
  simp only [mem_short]

def check (g : G) := decide (g ∈ listGroup (short π hinj d))

theorem check_iff (g : G) : check π hinj d g = true ↔ g ∈ shortGroup π := by
  rw [check,decide_eq_true_eq,generated_short]

variable (l : List G) (hl : listGroup l = ⊤)

def packet : Packet (shortGroup π) l.length :=
  let : Finite G := Finite.of_injective π hinj
  Packet.build _ (check π hinj d) (check_iff π hinj d) l hl _ (short_index π hinj)

abbrev representatives := (packet π hinj d l hl).tails

theorem covers (g : G) :
    ∃ z ∈ representatives π hinj d l hl, g * z⁻¹ ∈ shortGroup π :=
  (packet π hinj d l hl).covers g

theorem length_representatives : (representatives π hinj d l hl).length ≤
    2 ^ (242 * Fintype.card X) :=
  (packet π hinj d l hl).count.trans (short_index π hinj)

end GI.Auxiliary.SingleExponential.Forest.ShortList
