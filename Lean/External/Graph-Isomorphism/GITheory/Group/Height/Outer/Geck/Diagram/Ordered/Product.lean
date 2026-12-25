module

public import GITheory.Group.Height.Outer.Geck.Diagram.Ordered.Insertion

@[expose] public section

/-!
# Ordered products of distinct positive roots

Choose any list of positive roots without repetitions. The first
height where two parameter families differ can be detected in the
product by a pivot from that height. The order need not respect height.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    [Fintype ι] [P.IsReduced] {i j : ι} {g h x : Rep b K}

namespace Ordered

def product (b : P.Base) (L : List ι) (f : ι → K) : Rep b K :=
  (L.map (fun i => (frame b K i).element (f i))).prod

theorem product_cons (b : P.Base) (j : ι) (L : List ι) (f : ι → K) :
    product b (j::L) f = (frame b K j).element (f j) * product b L f := by
  simp [product]

theorem product_mem (b : P.Base) (L : List ι) (hp : ∀ j ∈ L, b.IsPos j) (f : ι → K) :
    product b L f ∈ (splitDatum b K).U := by
  induction L with
  | nil => exact (splitDatum b K).U.one_mem
  | cons j L ih =>
    rw [product_cons]
    exact (splitDatum b K).U.mul_mem (element_upper (hp j List.mem_cons_self) _)
      (ih (fun k hk => hp k (List.mem_cons_of_mem _ hk)))

theorem change_entry (C : Frame b K i) (hj : b.IsPos j)
    (hg : g ∈ (splitDatum b K).U) (hh : h ∈ (splitDatum b K).U) (a c : K)
    (hle : a ≠ c → height b (P.root i) ≤ height b (P.root j)) (hc : C = frame b K i) :
    C.read (g * (frame b K j).element a * h) - C.read (g * (frame b K j).element c * h) =
    if i = j then a - c else 0 := by
  subst C
  by_cases he : a = c
  · simp [he]
  rw [insert_read _ hg hh (((frame b K j).starts hj a).mono (hle he)),
    insert_read _ hg hh (((frame b K j).starts hj c).mono (hle he)),add_sub_add_left_eq_sub]
  split
  next hij => subst j; rw [Frame.read_element,Frame.read_element]
  next hij => rw [Frame.read_other _ _ hij,Frame.read_other _ _ hij,sub_zero]

theorem difference (L : List ι) (hn : L.Nodup) (hp : ∀ j ∈ L, b.IsPos j)
    (f f' : ι → K) (i : ι)
    (hle : ∀ j ∈ L, f j ≠ f' j → height b (P.root i) ≤ height b (P.root j))
    (hg : g ∈ (splitDatum b K).U) :
    (frame b K i).read (g * product b L f) - (frame b K i).read (g * product b L f') =
      if i ∈ L then f i - f' i else 0 := by
  induction L generalizing g with
  | nil => simp [product]
  | cons j L ih =>
    obtain ⟨hj,hn'⟩ := List.nodup_cons.mp hn
    have hp' := fun k hk => hp k (List.mem_cons_of_mem j hk)
    have hpj := hp j List.mem_cons_self
    have hu := (splitDatum b K).U.mul_mem hg (element_upper hpj (f' j))
    have h₁ := change_entry (frame b K i) hpj hg (product_mem b L hp' f)
      (f j) (f' j) (hle j List.mem_cons_self) rfl
    have h₂ := ih hn' hp' (fun k hk => hle k (List.mem_cons_of_mem _ hk)) hu
    rw [product_cons,product_cons,← mul_assoc,← mul_assoc,
      ← sub_add_sub_cancel _ ((frame b K i).read (g * (frame b K j).element (f' j) *
        product b L f)),h₁,h₂]
    by_cases hij : i = j
    · subst j; simp [hj]
    simp [hij]

theorem unique (L : List ι) (hn : L.Nodup) (hp : ∀ j ∈ L, b.IsPos j)
    {f f' : ι → K} (he : product b L f = product b L f') :
    ∀ i ∈ L, f i = f' i := by
  by_contra! h
  obtain ⟨i,hi,hne⟩ := h
  let S := L.toFinset.filter (fun j => f j ≠ f' j)
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hi,hne⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S (fun j => height b (P.root j)) hs
  obtain ⟨hk,hne⟩ := Finset.mem_filter.mp hk
  have hm := List.mem_toFinset.mp hk
  have hd := difference L hn hp f f' k (fun j hj hj' =>
    hmin j (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj,hj'⟩)) (splitDatum b K).U.one_mem
  simp only [he,sub_self,hm,↓reduceIte] at hd
  exact hne (sub_eq_zero.mp hd.symm)

end Ordered
end GI.Geck.Bruhat
end
