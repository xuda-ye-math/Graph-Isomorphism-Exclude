module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Refine.Endpoints
public import GIMachine.First.Atom.Prime.Power

@[expose] public section

/-!
# Prime order in a quotient

For a lift of a nonidentity element the first positive power lying
in the denominator is its quotient order. The prime order of the
chosen atom is at most the degree of the ambient action.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

variable {α β : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)}
    {B : ∀ i, (M i).NormalNode}

namespace Base

variable (h : Base (M := M) Γ u B)
include h

theorem quotientPeriod (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (q : α → ℕ) (hp : ∀ i, (q i).Prime) (hs : ∀ i, q i ≤ m i)
    (he : ∀ i, orderOf (QuotientGroup.mk' (B i).group (g i)) = q i) :
    Num Γ q := by
  have gh : Scan.Table Γ.bind (fun z => u z.1 (g z.1)) := Word.lift hg
  have bh : PermList Γ.bind (fun z => (B z.1).gens.map (u z.1)) := Word.lift h.lower
  have ht := gh.power h.degree.lift (Num.index Γ)
  have hz := bh.member ht h.degree.lift
  have hk := bit_and (bit_not (bit_isZero (Num.index Γ))) hz
  apply (Atom.Prime.locate (h.degree.add (Num.const Γ 1)) hk (Num.const Γ 1)).congr
  intro i
  have hm (n : ℕ) :
      (u i (g i) ^ n ∈ listGroup ((B i).gens.map (u i))) ↔ q i ∣ n := by
    rw [← map_pow,listGroup_map,Subgroup.mem_map_iff_mem (h.numbered i).faithful,
      (B i).generated,← he i,orderOf_dvd_iff_pow_eq_one,← map_pow]
    exact (QuotientGroup.eq_one_iff _).symm
  refine Parent.locate_first ⟨q i,Nat.lt_succ_of_le (hs i)⟩ ?_ ?_
  · exact bit_true ⟨(hp i).ne_zero,(hm _).mpr dvd_rfl⟩
  intro n hn hit
  have hz := (bit_eq _).mp hit
  exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz.1) ((hm n).mp hz.2))

theorem characteristic (g : ∀ i, (M i).G) (hg : Scan.Table Γ (fun i => u i (g i)))
    (hp : ∀ i, (orderOf (QuotientGroup.mk' (B i).group (g i))).Prime) :
    Num Γ (fun i => (atomPrime (M i) (B i) (g i) (hp i)).val) := by
  let q := fun i => atomPrime (M i) (B i) (g i) (hp i)
  refine h.quotientPeriod g hg _ (fun i => (q i).property.1)
    (fun i => (q i).property.2.1.trans_eq (h.numbered i).size) ?_
  intro i
  exact ((q i).property.1.eq_one_or_self_of_dvd _
    (orderOf_dvd_iff_pow_eq_one.mpr (q i).property.2.2)).resolve_left (hp i).ne_one

end Base
end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

