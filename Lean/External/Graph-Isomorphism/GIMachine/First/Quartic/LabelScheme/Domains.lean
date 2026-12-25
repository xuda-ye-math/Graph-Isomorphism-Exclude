module

public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-!
# Computing the two bisections

The parent table is indexed by original letters. First compute the image
of the active roster. The cluster cut is made on the resulting occupied
roster, then pulled back inside the current domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.LabelScheme

open GI.Tables GI.Tables.Label Formula Image

variable {α : Type} {Γ : Context α} {n m : α → ℕ}

def Parents (Γ : Context α) {n m : α → ℕ}
    (p : ∀ i, Fin (n i) → Fin (m i)) :=
  Word Γ (fun i => (Codec.nat.vector (n i)).put (fun j => (p i j).val))

variable {p : ∀ i, Fin (n i) → Fin (m i)} {A : ∀ i, Finset (Fin (n i))}
    {B : ∀ i, Finset (Fin (m i))}

theorem Parents.liftFin (h : Parents Γ p) (t : α → ℕ) :
    Parents (Γ.bindFin t) (fun z => p z.1) := Word.liftFin h t

theorem Parents.atPoint (h : Parents Γ p) {x : ∀ i, Fin (n i)}
    (hx : Num Γ (fun i => (x i).val)) : Num Γ (fun i => (p i (x i)).val) := by
  have z := Atom.Pointwise.payload (xs := fun i => List.ofFn (fun j => (p i j).val)) h
  apply (z.field hx).congr
  intro i
  rw [field_fields _ _ (by simp),List.getElem_ofFn]

theorem SetWord.parent (ha : SetWord Γ A) (hn : Num Γ n) (hm : Num Γ m) (hp : Parents Γ p) :
    SetWord Γ (fun i => (A i).image (p i)) := by
  let t := fun z : Σ i, Fin (m i) => n z.1
  have h := (ha.liftFin m).liftFin t
  have x := Num.finIndex (Γ.bindFin m) t
  have active := h.mem Sigma.snd x
  have par := ((hp.liftFin m).liftFin t).atPoint (x := Sigma.snd) x
  have first := (Num.finIndex Γ m).liftFin t
  apply make hm
  apply (bit_exists (Γ := Γ.bindFin m) (n := t) (q := fun z j => j ∈ A z.1 ∧ (p z.1 j).val = z.2.val)
    (hn.liftFin m) (bit_and active (bit_eq_num par first))).congr
  intro z
  simp only [Fin.val_inj,Finset.mem_image,t]

theorem SetWord.restrict (ha : SetWord Γ A) (hn : Num Γ n) (hp : Parents Γ p)
    (hb : SetWord Γ B) :
    SetWord Γ (fun i => (A i).filter fun j => p i j ∈ B i) := by
  have h := (ha.liftFin n).mem Sigma.snd (Num.finIndex Γ n)
  have x := (hp.liftFin n).atPoint (x := Sigma.snd) (Num.finIndex Γ n)
  have y := (hb.liftFin n).mem (fun z => p z.1 z.2) x
  apply make hn ((bit_and h y).congr ?_)
  intro i
  simp only [Finset.mem_filter]

theorem SetWord.single (ha : SetWord Γ A) (hc : ∀ i, (A i).card = 1) :
    Num Γ (fun i => (Subset.Domain.single (A i) (hc i)).val) := by
  let j := fun i => (⟨0, by rw [Subset.Domain.inside_length,hc i]; decide⟩ :
    Fin ((order (n i)).inside (A i)).length)
  apply (ha.get j (Num.const Γ 0)).congr
  intro i
  have h := (Subset.Domain.mem_inside _ (A i) _).mp (List.get_mem _ (j i))
  exact congrArg Fin.val (Finset.mem_singleton.mp (show _ ∈
    ({Subset.Domain.single (A i) (hc i)} : Finset (Fin (n i))) from
    (Subset.Domain.single_eq (A i) (hc i)) ▸ h))

theorem roster_bound {n : ℕ} (A : Finset (Fin n)) :
    (roster A).length ≤ n + 1 + n * n := by
  have hl : (((order n).inside A).map Fin.val).length ≤ n := by
    rw [List.length_map,Subset.Domain.inside_length]
    exact (Finset.card_le_univ A).trans (Fintype.card_fin n).le
  apply le_trans (Codec.nat.list_length_le _ n ?_)
  · exact Nat.add_le_add (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hl)
  · intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    rw [Codec.nat_length]
    exact z.isLt

end GI.RAM.First.Quartic.LabelScheme
