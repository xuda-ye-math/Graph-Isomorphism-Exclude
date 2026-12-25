module

public import Isomorphism.First.Alternative.Labels.Table
public import Isomorphism.First.Alternative.Kernel.Read
public import GIReduce.Bound.Cut.Blocks.Construction

@[expose] public section

/-!
# Reading the faithful permutation action

An input permutation represents the action of the inverse letter.
The opposite orientation is recovered by summing the unique preimage
index. No generator or inverse table is supplied separately.
-/

namespace GI.RAM.FrameTable.Labels

open Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {d : α → ℕ}
    {x : ∀ a, Faithful.Input (d a)}

def Source (Γ : Context α) {d : α → ℕ} (x : ∀ a, Faithful.Input (d a)) :=
  Word Γ (fun a => (x a).payload.encode)

theorem Source.word (h : Source Γ x) : Word Γ (fun a => (x a).payload.encode) := h

theorem Source.weaken (h : Source Γ x) {e : β → α} (i : Inclusion Γ Δ e) :
    Source Δ (fun z => x (e z)) := h.word.weaken i

theorem Source.liftFin (h : Source Γ x) (n : α → ℕ) :
    Source (Γ.bindFin n) (fun z => x z.1) := h.word.liftFin n

theorem Source.degree (h : Source Γ x) : Num Γ (fun a => (x a).degree) :=
  h.word.headField.congr (fun _ => field_zero _ _)

theorem Source.rows (h : Source Γ x) :
    Word Γ (fun a => Kernel.inputRows (x a).payload.encode) :=
  h.word.afterFields (Num.const _ 1)

theorem Source.count (h : Source Γ x) :
    Num Γ (fun a => (x a).cover.generators.length) :=
  h.rows.headField.congr fun _ => Kernel.input_count _

theorem inverse_search {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (∑ i : Fin n, if (σ i).val = j.val then i.val else 0) = (σ⁻¹ j).val := by
  rw [Finset.sum_eq_single_of_mem (σ⁻¹ j) (Finset.mem_univ _)]
  · simp
  intro i _ hi
  exact ite_eq_right fun he => hi (σ.injective ((Fin.ext he).trans (σ.apply_symm_apply j).symm))

variable {k : ∀ a, Fin (x a).cover.generators.length}
    {i j : ∀ a, Fin (x a).degree}

theorem Source.forward (h : Source Γ x)
    (hk : Num Γ (fun a => (k a).val)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (((x a).cover.generators.get (k a)).val (i a)).val) := by
  have hr := First.Meet.image_num (h.degree.add (Num.const _ 1)) h.rows hk hi
  apply (hr.sub (Num.const _ 1)).congr
  intro a
  rw [Kernel.input_at,Nat.add_sub_cancel]

theorem Source.negative (h : Source Γ x)
    (hk : Num Γ (fun a => (k a).val)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((x a).domain.ρ.act (i a) ((x a).cover.generators.get (k a))⁻¹).val) := by
  apply (h.forward hk hi).congr
  intro a
  rw [Faithful.Input.domain,RightAction.ofPerm_act,map_inv,inv_inv]
  rfl

theorem Source.positive (h : Source Γ x)
    (hk : Num Γ (fun a => (k a).val)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => ((x a).domain.ρ.act (i a) ((x a).cover.generators.get (k a))).val) := by
  let n := fun a => (x a).degree
  have pos := Num.finIndex Γ n
  have hit := (h.liftFin n).forward (k := fun z => k z.1) (i := fun z => z.2)
    (hk.liftFin n) pos
  apply (Num.sumFin h.degree (f := fun a j =>
    if (((x a).cover.generators.get (k a)).val j).val = (i a).val then j.val else 0)
    (hit.iteEq (hi.liftFin n) pos (Num.const _ 0))).congr
  intro a
  exact inverse_search _ _

theorem listed {G : Type} [Group G] (s : List G) (p : G → Prop) :
    (∃ k : Fin s.length, p (s.get k) ∨ p (s.get k)⁻¹) ↔ ∃ g ∈ Sift.letters s, p g := by
  constructor
  · rintro ⟨k,hk|hk⟩
    · exact ⟨_,List.mem_append_left _ (List.get_mem _ _),hk⟩
    · exact ⟨_,List.mem_append_right _ (List.mem_map_of_mem (List.get_mem _ _)),hk⟩
  rintro ⟨g,hg,hp⟩
  rcases List.mem_append.mp hg with hg|hg
  · obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨k,Or.inl hp⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hu
  exact ⟨k,Or.inr hp⟩

end GI.RAM.FrameTable.Labels
