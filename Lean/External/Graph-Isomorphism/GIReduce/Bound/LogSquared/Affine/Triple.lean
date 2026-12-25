module

public import GIReduce.Bound.LogSquared.Chief.Build
public import GIReduce.Vector.Affine.Entries.Presentation

@[expose] public section

/-!
# Short markers for factors above the listing threshold

Only the hit of the three-cycle search is needed. In particular,
recognizing an entire system of natural letters is unnecessary.
-/

set_option autoImplicit false
namespace GI.LogSquared.Affine
open GI.Tables.Fixed.Recognition GI.LogSquared.Models
variable {T : Type} [Group T] {d : ℕ} (z : Sample T d)

theorem nonidentity : z.marker ≠ 1 := by
  obtain ⟨v,_,_,f,h⟩ := z.witness
  intro he
  rw [he,map_one] at h
  exact h.isCycle.ne_one rfl

theorem triple : (conjugatesOf z.marker).ncard ≤ d^3 := by
  classical
  obtain ⟨v,hv,hd,f,h⟩ := z.witness
  have he : conjugatesOf z.marker ⊆ (z.triples.toFinset : Set T) := by
    intro t ht
    obtain ⟨g,rfl⟩ := isConj_iff.mp ht
    apply List.mem_toFinset.mpr
    apply ((z.spec f hv hd h).2 _).mpr
    simpa only [conjugate,inv_inv] using Sample.triple_conj f (g := z.marker) h g⁻¹
  exact (Set.ncard_le_ncard he).trans ((Set.ncard_coe_finset _).le.trans
    ((List.toFinset_card_le _).trans z.length))

theorem triple_orbit [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    (main : CFSG) (hd : EmbedsSym d T) :
    (ShortClass.orbit z.marker).ncard ≤ d ^ ShortClass.degreePower := by
  apply ShortClass.small main hd
  exact (triple z).trans (Nat.pow_le_pow_right (by have := hd.two_le; omega)
    ((by decide : 3 ≤ 2*248^2).trans (le_max_left _ _)))

end GI.LogSquared.Affine
