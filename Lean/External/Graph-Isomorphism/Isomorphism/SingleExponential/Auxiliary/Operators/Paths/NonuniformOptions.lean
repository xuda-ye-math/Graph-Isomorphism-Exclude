module

public import Isomorphism.SingleExponential.Auxiliary.Operators.Paths.NonuniformDeck

@[expose] public section

/-!
# Displaying all final steps of one row

Filter the common vertex numbering by the last-step predicate. The order
of the surviving vertices numbers both the linear tests and the blocks
of the smaller comparison.
-/

set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Operators.Paths
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module
open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double First.Quartic.Inflation First.Affine.Chart BasisRAM Ideals Aggregate Covering
open GI.RAM.Auxiliary.SingleExponential.Components GI.Sift

noncomputable section

open First.Quartic.LabelScheme

namespace Row

variable (r : Row)

open scoped Classical in
def available : Finset (Fin r.a.V) :=
  Finset.univ.filter (fun k => r.N.Last r.n r.v r.u (r.a.idx k))

theorem mem_available (j : Fin r.a.V) : j ∈ r.available ↔ r.N.Last r.n r.v r.u (r.a.idx j) := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

abbrev slots := (GI.Tables.Label.order r.a.V).inside r.available
abbrev count := r.slots.length

theorem mem_slots (j : Fin r.a.V) :
    j ∈ r.slots ↔ r.N.Last r.n r.v r.u (r.a.idx j) :=
  ((GI.Tables.Label.order r.a.V).mem_inside _ _).trans (r.mem_available j)

def get (k : Fin r.count) : r.Opt :=
  ⟨r.a.idx (r.slots.get k), (r.mem_slots _).mp (List.get_mem _ k)⟩

def options : Fin r.count ≃ r.Opt := Equiv.ofBijective r.get <| by
  constructor
  · intro i j e
    have nd := (GI.Tables.Label.order r.a.V).inside_nodup r.available
    exact nd.get_inj_iff.mp (r.a.idx.injective (congrArg Subtype.val e))
  · intro s
    have hmem : r.a.idx.symm s.val ∈ r.slots := by
      rw [r.mem_slots, Equiv.apply_symm_apply]
      exact s.property
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    exact ⟨i, Subtype.ext ((congrArg r.a.idx hi).trans (r.a.idx.apply_symm_apply _))⟩

theorem index_options (k : Fin r.count) :
    r.a.idx.symm (r.options k).val = r.slots.get k := r.a.idx.symm_apply_apply _

theorem count_eq : r.count = Nat.card r.Opt :=
  (Nat.card_fin r.count).symm.trans (Nat.card_congr r.options)

theorem pos : 0 < r.count := by
  have : Nonempty (Fin r.count) := r.nonempty.map r.options.symm
  exact Nat.zero_lt_of_lt this.some.isLt

end Row

variable {α β : Type} {Γ : Context α} {Δ : Context β} {r : α → Row}

namespace Seen

variable (h : Seen Γ r)
include h

theorem last (k : ∀ i, Fin (r i).a.V) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => bit (k i ∈ (r i).available)) := by
  apply (lastBit h.given (fun i => (r i).a.hf) (fun i => (r i).a.he)
    (fun i => (r i).n) h.depth
    (fun i => (r i).a.idx.symm (r i).v) (fun i => (r i).a.idx.symm (r i).u)
    k h.first h.second hk).congr
  intro i
  rw [Task.idx, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Row.mem_available]

theorem available : SetWord Γ (fun i => (r i).available) :=
  SetWord.make (A := fun i => (r i).available) (vertexCountNum h.given)
    ((h.liftFin (fun i => (r i).a.V)).last Sigma.snd (Num.finIndex Γ (fun i => (r i).a.V)))

theorem count : Num Γ (fun i => (r i).count) := h.available.length

theorem option (k : ∀ i, Fin (r i).count) (hk : Num Γ (fun i => (k i).val)) :
    Num Γ (fun i => ((r i).a.idx.symm ((r i).options (k i)).val).val) :=
  (h.available.get k hk).congr fun i => congrArg Fin.val ((r i).index_options _).symm

theorem number (s : ∀ i, (r i).Opt)
    (hs : Num Γ (fun i => ((r i).a.idx.symm (s i).val).val)) :
    Num Γ (fun i => ((r i).options.symm (s i)).val) := by
  let n := fun i => (r i).count
  have u := (h.liftFin n).option Sigma.snd (Num.finIndex Γ n)
  apply locate h.count (fun i => (r i).options.symm (s i))
  refine (bit_eq_num u (hs.liftFin n)).congr fun z => congrArg bit (propext ?_)
  exact Fin.val_inj.trans ((r z.1).a.idx.symm.injective.eq_iff.trans
    (Subtype.val_inj.trans (r z.1).options.eq_symm_apply.symm))

end Seen

end

end GI.RAM.Auxiliary.SingleExponential.Operators.Paths.Nonuniform
