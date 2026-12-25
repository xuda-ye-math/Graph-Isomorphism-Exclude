module

public import GITheory.Abelian.Heavy.Radical
public import GITheory.Position.Batches.Terminal

@[expose] public section

/-!
# Terminal derived candidates and their integer test

For a minimal normal subgroup of the radical-free quotient, take a
bounded derived series in the full preimage. Once the kernel commutes
with the derived subgroup, the mass check uses only the ambient group
and the minimal normal image. In particular the procedure needs no
separate computation of the order or the generators of the center.
-/

namespace GI.Abelian.Heavy

open GI.Height GI.Position.Batches Subgroup Function

variable {K Q : Type} [Group K] [Group Q] {f : K →* Q} {m : ℕ}
    {M : Subgroup Q}

def candidate (f : K →* Q) (m : ℕ) (M : Subgroup Q) : Subgroup K :=
  terminal (M.comap f) m

theorem candidate_zero : candidate f 0 M = M.comap f := by
  rw [candidate,terminal,Subgroup.derivedSeries_zero,Subgroup.map_top,subtype_range]

theorem candidate_succ : candidate f (m+1) M = ⁅candidate f m M,candidate f m M⁆ :=
  terminal_succ _ _

instance candidate_normal [M.Normal] : (candidate f m M).Normal := by
  induction m with
  | zero => rw [candidate_zero]; exact Subgroup.normal_comap _
  | succ m ih => rw [candidate_succ]; infer_instance

theorem candidate_image (hf : Surjective f) [Group.IsPerfect M] :
    (candidate f m M).map f = M := by
  induction m with
  | zero => rw [candidate_zero,map_comap_eq_self_of_surjective hf]
  | succ m ih => rw [candidate_succ,map_commutator,ih,commutator_eq_self]

variable [Finite K]

theorem accept_congr {E F : Subgroup K} [E.Normal] [F.Normal] (he : E = F) :
    Accept E ↔ Accept F := by subst F; rfl

theorem candidate_perfect (hm : Nat.card K ≤ 2^m) :
    Group.IsPerfect (candidate f m M) :=
  terminal_perfect _ m ((M.comap f).card_le_card_group.trans hm)

theorem Accept.recover [Group.IsSolvable f.ker] {E : Subgroup K} [E.Normal]
    (h : Accept E) (hm : Nat.card K ≤ 2^m) : candidate f m (E.map f) = E := by
  have := h.perfect
  have := candidate_perfect (f := f) (M := E.map f) hm
  exact le_antisymm (perfect_le_of_image_le (map_le_iff_le_comap.mpr (terminal_le _ m)))
    (perfect_le_terminal _ _ (map_le_iff_le_comap.mp le_rfl))

theorem candidate_iff [Finite Q] [Group.IsSolvable f.ker] [M.Normal] (hf : Surjective f)
    (free : RadicalFree Q) (hm : Nat.card K ≤ 2^m) (min : MinimalNormal M) :
    Accept (candidate f m M) ↔
    f.ker ≤ centralizer (candidate f m M : Set K) ∧ 2 * mass K < 3 * mass M := by
  have ha := nonabelian_minimum free min
  have := perfect_minimum min ha
  have he := candidate_image (m := m) (M := M) hf
  have strict (hc : f.ker ≤ centralizer (candidate f m M : Set K)) :
      2 * (mass (K ⧸ candidate f m M) + mass (center (candidate f m M))) <
        mass (candidate f m M ⧸ center (candidate f m M)) ↔
      2 * mass K < 3 * mass M := by
    obtain ⟨e⟩ := center_equiv min ha he hc
    have := mass.congr e
    have := Accept.split (candidate f m M)
    omega
  constructor
  · intro h
    have hc := h.central_soluble f.ker
    exact ⟨hc,(strict hc).mp h.strict⟩
  · rintro ⟨hc,big⟩
    have := candidate_perfect (f := f) (M := M) hm
    exact ⟨this,separation_of_minimal hf min he hc,(strict hc).mpr big⟩

theorem accept_iff_exists [Finite Q] [Group.IsSolvable f.ker] (hf : Surjective f)
    (free : RadicalFree Q) (hm : Nat.card K ≤ 2^m) (E : Subgroup K) [E.Normal] :
    Accept E ↔ ∃ M : Subgroup Q, ∃ _ : M.Normal, MinimalNormal M ∧
      candidate f m M = E ∧ f.ker ≤ centralizer (E : Set K) ∧ 2 * mass K < 3 * mass M := by
  constructor
  · intro h
    have n := (inferInstance : E.Normal).map f hf
    have min := h.minimal hf free
    have he := h.recover (f := f) hm
    have accept : Accept (candidate f m (E.map f)) := (accept_congr he).mpr h
    exact ⟨_,n,min,he,h.central_soluble _,((candidate_iff hf free hm min).mp accept).2⟩
  · rintro ⟨M,_,min,rfl,hc,big⟩
    exact (candidate_iff hf free hm min).mpr ⟨hc,big⟩

end GI.Abelian.Heavy
