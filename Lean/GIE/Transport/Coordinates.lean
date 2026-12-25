module

public import GIE.Transport.Moments

@[expose] public section

/-! # Relabeling acts on tensor positions before it acts on the listed rows -/

namespace GIE.Transport

open Finset

variable {I I' J J' : Type*}

def relabel (g : I ≃ I') (A : Family I) : Family I' :=
  A.map (Finset.mapEmbedding g.toEmbedding).toEmbedding

@[simp] theorem relabel_card (g : I ≃ I') (A : Family I) :
    (relabel g A).card = A.card := Finset.card_map _

theorem relabel_trans {I'' : Type*} (g : I ≃ I') (h : I' ≃ I'') (A : Family I) :
    relabel (g.trans h) A = relabel h (relabel g A) := by
  rw [relabel, relabel, relabel, Finset.map_map]
  congr 1
  ext x
  change _ ∈ Finset.map _ x ↔ _ ∈ Finset.map _ (Finset.map _ x)
  rw [Finset.map_map]
  rfl

@[simp] theorem relabel_refl (A : Family I) : relabel (Equiv.refl I) A = A := by
  have h : (Finset.mapEmbedding (Equiv.refl I).toEmbedding).toEmbedding =
      Function.Embedding.refl (Finset I) := by
    ext x
    change _ ∈ Finset.map _ x ↔ _
    simp
  rw [relabel,h,Finset.map_refl]

def Equivariant (g : I ≃ I') (f : J → Finset I) (f' : J' → Finset I') (e : J ≃ J') : Prop :=
  ∀ j, f' (e j) = (f j).map g.toEmbedding

theorem first_equivariant (g : I ≃ I') :
    Equivariant g first first (Equiv.optionCongr g) := by
  rintro (_|i) <;> simp [first]

variable [DecidableEq I] [DecidableEq I']

theorem Equivariant.square {g : I ≃ I'} {f : J → Finset I} {f' : J' → Finset I'}
    {e : J ≃ J'} (he : Equivariant g f f' e) :
    Equivariant g (square f) (square f') (e.prodCongr e) := by
  rintro ⟨i,j⟩
  simp [Transport.square,he i,he j, Finset.map_union]

variable (K : Type*) [Field K]

theorem entry_relabel (g : I ≃ I') (A : Family I) (s : Finset I) :
    entry K (relabel g A) (s.map g.toEmbedding) = entry K A s := by
  rw [entry, relabel, Finset.sum_map,entry]
  apply sum_congr rfl
  intro a _
  change indicator K _ (a.map g.toEmbedding) = _
  simp only [indicator, Finset.map_subset_map]

theorem moment_relabel (A : Family I) {g : I ≃ I'} {f : J → Finset I}
    {f' : J' → Finset I'} {e : J ≃ J'} (he : Equivariant g f f' e) (i : J) :
    moment K (relabel g A) f' (e i) = moment K A f i := by
  rw [moment, he, entry_relabel]
  rfl

theorem final_test [Fintype I'] (A : Family I) (B : Family I') {d : ℕ}
    {g : I ≃ I'} {f : J → Finset I} {f' : J' → Finset I'} {e : J ≃ J'}
    (he : Equivariant g f f' e) (hf : Covers f' d)
    (hd : min (Fintype.card I') (Nat.log 2 (A.card+B.card)) ≤ d) :
    (∀ i, moment K A f i = moment K B f' (e i)) ↔ relabel g A = B := by
  rw [← detect_moment K (relabel g A) B f' hf (by simpa only [relabel_card] using hd)]
  constructor
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact (moment_relabel K A he i).trans (h i)
  · intro h i
    rw [← moment_relabel K A he i, h]

end GIE.Transport
