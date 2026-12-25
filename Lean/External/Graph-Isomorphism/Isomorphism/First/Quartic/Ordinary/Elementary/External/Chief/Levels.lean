module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Advance

@[expose] public section

/-!
# Recovering a successful chief series from its ordered denominators
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d}

open scoped Classical in
def seedAt (B : N.NormalNode) : N.G :=
  if h : B.group ≠ ⊤ then
    (refineHead N B (B.oneStep N.domain N.gens N.generated h)).link.seed
  else 1

omit [DecidableEq P] in
private theorem seed_first {B U : N.NormalNode} (T : Tail N U) (x : N.ChiefLink B U)
    (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤) :
    ((T.prepend x hc).link (0 : Fin (T.n+1))).seed = x.seed := by
  cases T with
  | mk n level first last link center =>
    subst U
    rfl

omit [DecidableEq P] in
private theorem seed_later {B U : N.NormalNode} (T : Tail N U) (x : N.ChiefLink B U)
    (hc : N.action.layerCenter B.group = N.action.intertwiners ⊤) (i : Fin T.n) :
    ((T.prepend x hc).link i.succ).seed = (T.link i).seed := by
  apply congrArg ChiefLink.seed
  rfl

private theorem tail_of_right {X Y Z : Type*} {f : Y → Z} {x : X ⊕ Y} {z : Z}
    (h : x.map id f = .inr z) : ∃ y, x = .inr y ∧ f y = z := by
  cases x with
  | inl => cases h
  | inr y => exact ⟨y,rfl,Sum.inr.inj h⟩

structure MatchesRun (hs : N.action.Simple) (hn : 0 < N.dimension) {B : N.NormalNode}
    (T : Tail N B) : Prop where
  level : ∀ i, T.level i = (advance hs hn)^[i.val] B
  seed : ∀ i, (T.link i).seed = seedAt (T.level i.castSucc)

variable (hs : N.action.Simple) (hn : 0 < N.dimension) (B : N.NormalNode)

theorem scan_right (k : ℕ) (hc : Nat.card N.G ≤ 2 ^ k * Nat.card B.group)
    (T : Tail N B) (h : (scan hs hn k B hc).answer = .inr T) : MatchesRun hs hn T := by
  induction k generalizing B with
  | zero =>
    rw [scan] at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
      exact ⟨fun i => by fin_cases i; rfl,fun i => Fin.elim0 i⟩
    rename_i ht
    rw [pow_zero,one_mul] at hc
    exact False.elim (ht ((atTop B).mpr
      (B.group.eq_top_of_card_eq (le_antisymm B.group.card_le_card_group hc))))
  | succ k ih =>
    rw [scan] at h
    dsimp only at h
    split at h
    · cases h
    rename_i he hh
    have hi : inspect hs hn B = .equal he := hh
    split at h
    · cases h
      exact ⟨fun i => by fin_cases i; rfl,fun i => Fin.elim0 i⟩
    rename_i ht
    have ok : grows hs hn B := ⟨by rw [interruption,hi],mt (atTop B).mpr ht⟩
    simp only [Ledger.extend] at h
    obtain ⟨U,hu,rfl⟩ := tail_of_right h
    have hw := ih _ _ U hu
    constructor
    · change ∀ i : Fin (U.n+1+1), (Fin.cons (α := fun _ => N.NormalNode) B U.level i) = (advance hs hn)^[i.val] B
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Fin.cons_succ,Fin.val_succ,Function.iterate_succ_apply,
          show advance hs hn B = _ from dite_eq_left ok]
        exact hw.level i
    · intro i
      change Fin (U.n+1) at i
      cases i using Fin.cases with
      | zero =>
        rw [seed_first]
        change _ = seedAt B
        rw [seedAt,dite_eq_left ok.2]
      | succ i =>
        rw [seed_later]
        change _ = seedAt (Fin.cons (α := fun _ => N.NormalNode) B U.level i.castSucc.succ)
        rw [Fin.cons_succ]
        exact hw.seed i


def Settled (C : N.Chief) : Prop :=
  (search N C.simple C.positive).answer = .inr C

variable {C : N.Chief} (h : Settled C)
include h

namespace Settled

theorem data :
    (∀ i, C.level i = node N C.simple C.positive i.val) ∧
      (∀ i, C.seed i = seedAt (C.lower i)) := by
  simp only [Settled,search,Ledger.map] at h
  obtain ⟨T,ht,eq⟩ := tail_of_right h
  rw [← eq]
  have hw := scan_right _ _ _ _ _ T ht
  exact ⟨hw.level,hw.seed⟩

theorem bound : C.n ≤ Fintype.card P ^ 2 :=
  ((search N C.simple C.positive).success C h).le.trans
    (search N C.simple C.positive).length

theorem at_top (i : ℕ) :
    (node N C.simple C.positive i).group = ⊤ ↔ C.n ≤ i := by
  by_cases hi : i < C.n
  · have he : C.lower ⟨i,hi⟩ = node N C.simple C.positive i := h.data.1 _
    rw [← he]
    exact iff_of_false ((C.step ⟨i,hi⟩).strict.trans_le le_top).ne hi.not_ge
  have he : node N C.simple C.positive C.n = C.level (Fin.last C.n) :=
    (h.data.1 (Fin.last C.n)).symm
  have hk : ¬grows C.simple C.positive (node N C.simple C.positive C.n) := by
    rw [he]
    exact fun u => u.2 C.last
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
  have eq : node N C.simple C.positive i = node N C.simple C.positive C.n := by
    rw [hj, Nat.add_comm]
    exact (Function.iterate_add_apply _ _ _ _).trans
      (stopped C.simple C.positive _ hk j)
  rw [eq,he]
  exact iff_of_true C.last (le_of_not_gt hi)

end Settled


end GI.Vector.Affine.Frame.Chief
