module

public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# Numbering a single factor after an order test

A regular orbit traversal of the factor lists each element exactly
once. The length is known before starting the traversal.
-/

namespace GI.Tables.Fixed.Numbering

open GI.Sift

variable {A M T : Type} [Group A] [Group M] [Group T]

theorem order (q : A →* M) (K : Subgroup A) (hk : q.ker ≤ K) :
    Nat.card q.ker * Nat.card (K.map q) = Nat.card K := by
  have h := (q.subgroupMap K).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr (q.subgroupMap_surjective K),
    Subgroup.card_top,Subgroup.ker_subgroupMap] at h
  rwa [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hk).toEquiv]

def regular (T : Type) [Group T] : RightAction T T where
  act := (· * ·)
  act_one := mul_one
  act_mul x g h := (mul_assoc x g h).symm

variable [DecidableEq T] (l : List T) (n : ℕ)

def elements := stages (regular T) 1 l n

theorem distinct : (elements l n).Nodup :=
  (stages_nodup (regular T) 1 l n).of_map _

variable [Finite T] (hl : listGroup l = ⊤) (hn : Nat.card T = n)

include hl hn in
theorem complete (x : T) : x ∈ elements l n := by
  have h := reached_complete (regular T) 1 l id
    (fun g _ => ⟨_,rfl⟩) n hn.le (show x ∈ listGroup l from hl.symm ▸ Subgroup.mem_top _)
  obtain ⟨r,hr,he⟩ := (mem_reached _ _ _).mp h
  have he' : r = x := by simpa [regular] using he
  exact he' ▸ hr

def lookup : T ≃ Fin (elements l n).length where
  toFun x := ⟨_, List.idxOf_lt_length_of_mem (complete l n hl hn x)⟩
  invFun := (elements l n).get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf (distinct l n) i)

def number : T ≃ Fin n :=
  let f := lookup l n hl hn
  have he : (elements l n).length = n :=
    (Nat.card_fin _).symm.trans ((Nat.card_congr f.symm).trans hn)
  f.trans (finCongr he)

end GI.Tables.Fixed.Numbering
