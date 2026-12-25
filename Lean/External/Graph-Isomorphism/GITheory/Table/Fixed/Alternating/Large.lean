module

public import GITheory.Table.Fixed.Alternating.Size
public import GITheory.Group.Primitive.Order
public import GITheory.Group.Simple.PerfectFixed

@[expose] public section

/-!
# Large maximal subgroups of alternating groups

A large maximal subgroup has an invariant proper partition with a
large cell. Its small cells, if present, are invariant individually.
The perfect residual fixes those small cells pointwise.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Alternating

def limit (n : ℕ) := (n / 2).factorial * 2 ^ (97 * n)

theorem limit_small (n : ℕ) :
    (n / 2).factorial * 4 ^ n ≤ limit n := by
  apply Nat.mul_le_mul_left
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by decide : 4 ≤ 2 ^ 97) _

theorem limit_direct (n : ℕ) : 2 ^ (97 * n) ≤ limit n :=
  Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

namespace Partition

variable {X G : Type} [Fintype X] [DecidableEq X] [Group G]
  {L : Subgroup (alternatingGroup X)}

structure Large (L : Subgroup (alternatingGroup X)) (r : Setoid X) : Prop where
  equal : L = preserving r
  proper : r ≠ ⊤
  large : ∃ x, 5 ≤ (cell r x).card
  stable : ∀ x, (cell r x).card ≤ 4 → ∀ g ∈ L, r x (g.val x)

theorem faith (L : Subgroup (alternatingGroup X)) : Function.Injective (action L).toPerm := by
  rw [action,RightAction.toPerm_ofPerm]
  exact (alternatingGroup X).subtype_injective.comp L.subtype_injective

theorem imprimitive (hm : IsCoatom L) (hl : limit (Fintype.card X) < Nat.card L) :
    ¬ (action L).Primitive := by
  intro h
  have hn : ¬ alternatingGroup X ≤ (action L).toPerm.range := by
    rw [action,RightAction.toPerm_ofPerm]
    intro he
    apply hm.1
    apply top_unique
    intro g _
    obtain ⟨k,hk⟩ := he g.property
    exact (show k.val = g from Subtype.ext hk) ▸ k.property
  have hu := (action L).primitive_order h hn
  rw [← Nat.card_congr (MonoidHom.ofInjective (faith L)).toEquiv,
    Nat.card_eq_fintype_card (α := X)] at hu
  exact hl.not_ge (hu.trans (limit_direct _))

theorem large (hv : 5 ≤ Fintype.card X) (hm : IsCoatom L)
    (hl : limit (Fintype.card X) < Nat.card L) : ∃ r, Large L r := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases ht : (action L).Transitive
  · have he : ∃ r, (action L).Invariant r ∧ r ≠ ⊥ ∧ r ≠ ⊤ := by
      by_contra! hn
      exact imprimitive hm hl ⟨ht,inferInstance,fun r hr => or_iff_not_imp_left.mpr (hn r hr)⟩
    obtain ⟨r,hr,hb,hp⟩ := he
    have h (x : X) : 5 ≤ (cell r x).card := by
      by_contra! hs
      exact hl.not_ge ((small (faith L) hr ht hb x (Nat.le_of_lt_succ hs)).trans (limit_small _))
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    exact ⟨r,maximal hv hm hr hb hp,hp,⟨x,h x⟩,fun y hy => False.elim (by have := h y; omega)⟩
  let r := (action L).orbitPartition ⊤
  have hs (g : L) (x : X) : r x ((action L).toPerm g x) :=
    ⟨g⁻¹,Subgroup.mem_top _,rfl⟩
  have hp : r ≠ ⊤ := by
    intro he
    apply ht
    intro x y
    obtain ⟨g,_,hg⟩ := Setoid.eq_top_iff.mp he x y
    exact ⟨g,hg⟩
  have he : ∃ x, 5 ≤ (cell r x).card := by
    by_contra! hn
    have h := pointwise (faith L) (r := r) (fun g x => r.symm (hs g x))
      (fun x => Nat.le_of_lt_succ (hn x))
    exact hl.not_ge (h.trans ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (limit_small _)))
  have hb : r ≠ ⊥ := by
    intro h
    obtain ⟨x,hx⟩ := he
    have he' : cell r x = {x} := by ext y; rw [mem,h,Setoid.bot_def,Finset.mem_singleton,eq_comm]
    rw [he',Finset.card_singleton] at hx
    omega
  refine ⟨r,maximal hv hm ((action L).orbit_invariant ⊤) hb hp,hp,he,?_⟩
  intro x _ g hg
  have hu := hs ⟨g,hg⟩ x
  rw [action,RightAction.toPerm_ofPerm] at hu
  exact hu

variable {r : Setoid X} (hr : Large L r) {f : G →* alternatingGroup X}

include hr in
theorem Large.block (hf : Function.Injective f) (hle : f.range ≤ L)
    [Group.IsPerfect f.range] (hfull : ∀ s : Finset X, 5 ≤ s.card → onLetters s ≤ L →
      onLetters s ≤ f.range) (g : G) (hg : g ≠ 1) : ∃ s, Block f g s := by
  have he : ∃ x, (f g).val x ≠ x := by
    by_contra! hn
    apply hg
    apply hf
    rw [map_one]
    exact Subtype.ext (Equiv.ext hn)
  obtain ⟨x,hx⟩ := he
  have hm : x ∈ cell r x := (mem _ _ _).mpr (r.refl _)
  have hl : 5 ≤ (cell r x).card := by
    by_contra! hn
    let ρ := RightAction.ofPerm (alternatingGroup X).subtype
    have hs : ∀ y ∈ cell r x, ∀ a ∈ f.range, ρ.act y a ∈ cell r x := by
      intro y hy a ha
      have h := r.trans (hr.stable x (Nat.le_of_lt_succ hn) _ (L.inv_mem (hle ha)))
        (((show a⁻¹ ∈ preserving r from hr.equal ▸ L.inv_mem (hle ha)) x y).mp
          ((mem _ _ _).mp hy))
      exact (mem _ _ _).mpr h
    have ht := ρ.perfect_small f.range _ (Nat.le_of_lt_succ hn) hs x hm
    have hu := (ρ.mem_stabilizer x (f g)⁻¹).mp
      (ht (f.range.inv_mem ⟨g,rfl⟩))
    apply hx
    simpa only [ρ,RightAction.ofPerm_act,map_inv,inv_inv,Subgroup.coe_subtype] using hu
  refine ⟨_,hl,Partition.proper _ hr.proper x,⟨x,hm,hx⟩,hfull _ hl ?_,?_⟩
  · rw [hr.equal]
    exact supported r x
  intro k
  rw [translates r (show f k ∈ preserving r from hr.equal ▸ hle ⟨k,rfl⟩)]
  exact separated _ _ _

end Partition

end GI.Tables.Fixed.Recognition
