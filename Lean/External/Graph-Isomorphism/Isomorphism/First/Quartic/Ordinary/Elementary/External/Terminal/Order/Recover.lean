module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Digits

@[expose] public section

/-!
# Recovering a permutation from its graph

There is exactly one target for each source. Testing all targets and
summing the successful indices computes the permutation in the required
one-based wire format. Apply this construction also to a generator list.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful

variable {α : Type} {Γ : Context α} {m : α → ℕ}

private theorem unique_sum {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, bit (i = j) * j.val) = i.val := by
  rw [Finset.sum_eq_single i]
  · rw [bit_true rfl,one_mul]
  · exact fun j _ hj => by rw [bit_false (Ne.symm hj),zero_mul]
  · simp

theorem recover (f : ∀ a, Perm (m a)) (hm : Num Γ m)
    (test : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ i j : ∀ z, Fin (m (e z)), Num Δ (fun z => (i z).val) →
        Num Δ (fun z => (j z).val) → Num Δ (fun z => bit (f (e z) (i z) = j z))) :
    Scan.Table Γ f := by
  let n := fun z : Σ a, Fin (m a) => m z.1
  let Δ := (Γ.bindFin m).bindFin n
  have h := test (Δ := Δ) (fun z => z.1.1) ⟨some ∘ some,fun _ _ => rfl⟩
    (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ m).liftFin n) (Num.finIndex _ n)
  apply Scan.table hm
  exact (Num.sumFin (hm.liftFin m)
    (f := fun z j => bit (f z.1 z.2 = j) * j.val)
    (h.mul (Num.finIndex _ n))).congr fun z => unique_sum _

theorem permList {X : α → Type} (l : ∀ a, List (X a)) (f : ∀ a, X a → Perm (m a))
    (hl : Num Γ (fun a => (l a).length))
    (hf : Scan.Table (Γ.bindFin (fun a => (l a).length))
      (fun z => f z.1 ((l z.1).get z.2))) :
    PermList Γ (fun i => (l i).map (f i)) := by
  apply PermList.build (hl.congr fun _ => (List.length_map _).symm)
  apply (Restrict.flatMap_word (l := l)
    (f := fun i x => (Codec.permutation (m i)).put (f i x)) hl hf).congr
  intro i
  rw [List.flatMap_map]

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan
