module

public import GIMachine.Quartic.Affine.Scalars.Slot
public import GIMachine.Quartic.Solvable.Selection.Cosets
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Shape
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Reading the representatives of a native elementary section

Compute the cap from the rank of the slot. Representatives remain in
the original permutation domain. Equality in the section is tested by
membership in the displayed lower subgroup.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.ChiefStep Image
open GI.Position.Batches GI.Vector.Coordinates.ChiefSection
open GI.RAM.First.Affine.Chart

variable {α : Type} {Γ : Context α} {m : α → ℕ}

theorem section_lifts {G : α → Type} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (u : ∀ i, G i →* Perm (m i)) (hu : ∀ i, Function.Injective (u i))
    (L H : ∀ i, Subgroup (G i)) [∀ i, (L i).Normal]
    (l s : ∀ i, List (G i)) (hl : ∀ i, listGroup (l i) = L i) (hs : ∀ i, listGroup (s i) = H i)
    (hn : Num Γ m) (hb : Num Γ (fun i => Nat.card (sectionGroup (L i) (H i))))
    (lo : PermList Γ (fun i => (l i).map (u i))) (hi : PermList Γ (fun i => (s i).map (u i))) :
    PermList Γ (fun i => (Order.lifts (L i) (H i) (s i) (hs i)).map
      ((u i).comp (H i).subtype)) := by
  let K := fun i => (project (L i) (H i)).ker
  let f := fun i => (u i).comp (H i).subtype
  let t := fun i => GI.Tables.inside (H i) (s i) (hs i)
  have hm : Seed.Matches Γ (fun i => cosets (K i)) (fun _ => QuotientGroup.mk 1) f := by
    intro β Δ e port hp x y hx hy
    have hw := hn.pull e port hp
    apply (PermList.member (Word.pull lo e port hp) (hx.mul (hy.inv hw) hw) hw).congr
    intro z
    change bit (u (e z) (x z).val * (u (e z) (y z).val)⁻¹ ∈
      listGroup ((l (e z)).map (u (e z)))) = _
    rw [← map_inv,← map_mul,listGroup_map,Subgroup.mem_map_iff_mem (hu (e z)),hl]
    apply congrArg bit
    apply propext
    rw [cosets_iff,MonoidHom.mem_ker,project_kernel]
    rfl
  have ht : PermList Γ (fun i => (t i).map (f i)) := by
    apply Word.congr hi
    intro i
    have e := congrArg (List.map (u i)) (GI.Tables.inside_map (H i) (s i) (hs i))
    rw [List.map_map] at e
    exact congrArg (Codec.permutation (m i)).list.put e.symm
  exact Solvable.Selection.tails_word K f t (fun i => Order.test (L i) (H i))
    (fun i => Order.test_ok (L i) (H i)) hn hb ht (fun i => (Order.index (L i) (H i)).le) hm

namespace Data

variable {p d : α → ℕ} [∀ a, Fact (p a).Prime] {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    (v : ∀ a, Descent.View (M a) (u a)) (C : ∀ a, (M a).Chief)
    (j : ∀ a, (C a).otherSlots) (ha : ∀ a, 2 ≤ (C a).nativeDim (j a).val)
    (lo : PermList Γ (fun a => ((C a).lower (j a).val).gens.map (u a)))
    (hi : PermList Γ (fun a => ((C a).upper (j a).val).gens.map (u a)))

include h v lo hi ha

theorem elementaryOrder : Num Γ (fun a => Nat.card
    (sectionGroup ((C a).lower (j a).val).group ((C a).upper (j a).val).group)) := by
  have hs := h.slotSize v C (fun a => (j a).val) lo hi
  exact (hs.mul hs).congr (fun a => by rw [(C a).section_size (j a) (ha a),sq])

theorem elementaryPrime :
    Num Γ (fun a => Nat.minFac ((C a).nativeDim (j a).val ^ 2)) := by
  have hs := h.slotSize v C (fun a => (j a).val) lo hi
  apply Atom.Prime.factor ((hs.mul hs).congr fun a => (sq _).symm)
  intro a
  exact pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (ha a)) _

theorem elementaryLifts :
    PermList Γ (fun a =>
      let L := (C a).lower (j a).val
      let H := (C a).upper (j a).val
      (Order.lifts L.group H.group H.gens H.generated).map ((u a).comp H.group.subtype)) :=
  section_lifts u (fun a => (v a).faithful) (fun a => ((C a).lower (j a).val).group)
    (fun a => ((C a).upper (j a).val).group)
    (fun a => ((C a).lower (j a).val).gens) (fun a => ((C a).upper (j a).val).gens)
    (fun a => ((C a).lower (j a).val).generated) (fun a => ((C a).upper (j a).val).generated)
    h.degree (h.elementaryOrder v C j ha lo hi) lo hi

end Data
end GI.RAM.First.Quartic.Inflation.Affine
