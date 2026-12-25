module

public import GIReduce.Auxiliary.SingleExponential.Operators.Paint
public import GIReduce.Auxiliary.Normalization.Packet
public import GIReduce.Bound.Ordinary.TopPrincipal.Stabilize.RosterCycles

@[expose] public section

/-!
# An ordered universal permutation domain

Above each paint assignment enumerate right coset representatives using
the swaps on the original point list. Their inverses represent the left
cosets of the universal domain. The total length and surjectivity force
the resulting numbering to be bijective.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Operators.PaintOrder

open Coloring Equiv Normalization GI.Position.Batches.Mixed
open scoped Classical

abbrev Slot (X : Type) [Fintype X] := Tests X × Perm X

variable {X : Type} [Fintype X] [DecidableEq X] (d : Tables.Subset.Domain X)

def check (c : Tests X) (g : Perm X) := decide (g ∈ oriented c.val)

theorem check_iff (c : Tests X) (g : Perm X) : check c g = true ↔ g ∈ oriented c.val :=
  by simp [check]

theorem index_bound (c : Tests X) : (oriented c.val).index ≤ 2 ^ (4002 * Fintype.card X) :=
  (oriented_index c.property).trans_eq (congrArg (2^·) (by omega))

def packet (c : Tests X) : Packet (oriented c.val) (Roster.swaps d.points).length :=
  Packet.build _ (check c) (check_iff c) _ (Roster.swaps_top d.points d.full) _ (index_bound c)

def fiber (c : Tests X) : List (Slot X) := (packet d c).tails.map (Prod.mk c)

def slots := (tests d).flatMap (fiber d)

def value (s : Slot X) : Domain X := ⟨s.1,QuotientGroup.mk s.2⁻¹⟩

theorem moved (s t : Slot X) (g : Perm X) :
    move X g (value s) = value t ↔ s.1 = t.1 ∧ t.2 * g * s.2⁻¹ ∈ oriented s.1.val := by
  rcases s with ⟨c,a⟩
  rcases t with ⟨e,b⟩
  change (⟨c,QuotientGroup.mk (g * a⁻¹)⟩ : Domain X) = ⟨e,QuotientGroup.mk b⁻¹⟩ ↔
    c = e ∧ b * g * a⁻¹ ∈ oriented c.val
  constructor
  · intro he
    obtain rfl := (Sigma.mk.inj he).1
    have h := QuotientGroup.eq.mp (eq_of_heq (Sigma.mk.inj he.symm).2)
    exact ⟨rfl,by rwa [inv_inv,← mul_assoc] at h⟩
  rintro ⟨rfl,h⟩
  exact congrArg (Sigma.mk c) (QuotientGroup.eq.mpr (by rw [inv_inv,← mul_assoc]; exact h)).symm

def point (j : Fin (slots d).length) : Domain X := value ((slots d).get j)

theorem onto : Function.Surjective (point d) := by
  rintro ⟨c,q⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨t,ht,he⟩ := (packet d c).covers a⁻¹
  have hm : (c,t) ∈ slots d :=
    List.mem_flatMap.mpr ⟨c,member d c,List.mem_map.mpr ⟨t,ht,rfl⟩⟩
  obtain ⟨j,hj⟩ := List.get_of_mem hm
  refine ⟨j,?_⟩
  rw [point,hj]
  exact congrArg (Sigma.mk c) (QuotientGroup.eq.mpr he).symm

theorem bijective : Function.Bijective (point d) := by
  let _ := Fintype.ofFinite (Tests X)
  apply (onto d).bijective_of_nat_card_le
  have h : (tests d).toFinset = Finset.univ :=
    Finset.ext fun c => iff_of_true (List.mem_toFinset.mpr (member d c)) (Finset.mem_univ _)
  rw [Nat.card_fin,slots,List.length_flatMap,← List.sum_toFinset _ (nodup d),h,Nat.card_sigma]
  apply Finset.sum_le_sum
  intro c _
  rw [fiber,List.length_map,← Subgroup.index_eq_card]
  exact (packet d c).count

def number : Domain X ≃ Fin (slots d).length := (Equiv.ofBijective _ (bijective d)).symm

theorem slot_count : (slots d).length = Nat.card (Domain X) := by
  rw [← Nat.card_congr (number d).symm, Nat.card_fin]

theorem bound : (slots d).length ≤ 2 ^ (8003 * Fintype.card X) :=
  (slot_count d).trans_le (domain_card X)

def action := (number d).permCongrHom.toMonoidHom.comp (move X)

theorem action_iff (g : Perm X) (j k : Fin (slots d).length) :
    action d g j = k ↔
      ((slots d).get j).1 = ((slots d).get k).1 ∧
        ((slots d).get k).2 * g * ((slots d).get j).2⁻¹ ∈ oriented ((slots d).get j).1.val := by
  rw [← moved]
  exact (number d).eq_symm_apply.symm

end GI.Auxiliary.SingleExponential.Operators.PaintOrder
