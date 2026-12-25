module

public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Exact right transversals and their subgroup generators
-/

namespace GI.LogSquared.Coordinates

namespace RightCosets

open GI.Position.Batches GI.Tables.Bounded GI.Sift

variable {G : Type} [Group G] (L : Subgroup G) (check : G → Bool)
    (ok : ∀ g, check g = true ↔ g ∈ L) (s : List G) (cap : ℕ)

def Distinct (rs : List G) : Prop :=
  (rs.map ((cosets L).act (QuotientGroup.mk 1))).Nodup

theorem distinct : Distinct L (tails L check ok s cap) := by
  let _ := cosetEq L check ok
  unfold tails Distinct
  dsimp only
  cases he : representatives (cosets L) (QuotientGroup.mk 1) s cap with
  | none => exact List.nodup_nil
  | some rs =>
    cases cap with
    | zero => contradiction
    | succ k =>
      obtain ⟨_,n,rfl,_⟩ := search_success (n := 0) he (by simp [stages])
      exact stages_nodup _ _ _ _

theorem count [Finite G] {rs : List G} (hd : Distinct L rs) (hc : Covers L rs) :
    rs.length = L.index := by
  classical
  let _ := Fintype.ofFinite (G ⧸ L)
  let a := (cosets L).act (QuotientGroup.mk 1)
  have he : (rs.map a).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨r,hr,hm⟩ := hc x.out⁻¹
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨r,hr,by
      rw [← (cosets_iff L _ _)] at hm
      exact hm.symm.trans (by rw [cosets_apply,inv_inv]; exact Quotient.out_eq x)⟩
  rw [Subgroup.index_eq_card,Nat.card_eq_fintype_card,← Finset.card_univ,← he,
    List.toFinset_card_of_nodup hd,List.length_map]

structure Output (rs gs : List G) : Prop where
  covers : Covers L rs
  distinct : Distinct L rs
  generated : listGroup gs = L

theorem output [Finite G] (hs : listGroup s = ⊤) (hi : L.index ≤ cap) :
    Output L (tails L check ok s cap) (smallGenerators L check ok s cap) :=
  ⟨(tails_spec L check ok s cap hs hi).2,distinct L check ok s cap,
    (smallGenerators_spec L check ok s cap hs hi).1⟩

end RightCosets

end GI.LogSquared.Coordinates

