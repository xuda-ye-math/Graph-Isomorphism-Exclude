module

public import GIMachine.Quartic.Aligned.Common.Input
public import GIMachine.First.Atom.Probe.Fix
public import GIMachine.First.Image.Locate

@[expose] public section

/-!
# Equality of two point stabilizers from visible generators

The computation uses ordinary permutations on the original points.
The mathematical comparison is invariant under replacing a generating
list by any ordered presentation of the same image subgroup.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked GI.Faithful.Linked.CommonData

abbrev plain (n : ℕ) : Atom.View where
  G := Perm n
  X := Fin n
  D := {
    ρ := RightAction.ofPerm (MonoidHom.id (Perm n))
    faithful := by rw [RightAction.toPerm_ofPerm]; exact Function.injective_id
    points := List.finRange n
    covers := List.mem_finRange
    nodup := List.nodup_finRange n }
  n := n
  e := Equiv.refl _
  order := List.map_id _

theorem plain_list (n : ℕ) (l : List (Perm n)) :
    l.map (plain n).act = l := by
  change l.map ((Equiv.refl (Fin n)).permCongrHom.toMonoidHom.comp
    (RightAction.ofPerm (MonoidHom.id (Perm n))).toPerm) = _
  rw [RightAction.toPerm_ofPerm]
  exact List.map_id _

theorem same_image {G : Type} [Group G] {n : ℕ} (ρ : G →* Perm n)
    (l : List G) (r : List (Perm n)) (hr : listGroup r = (listGroup l).map ρ)
    (p q : Fin n) :
    Names.both (MonoidHom.id (Perm n)) r p q = true ↔ Names.both ρ l p q = true := by
  rw [Names.both_iff,Names.both_iff,hr]
  constructor
  · exact fun h g hg => h _ (Subgroup.mem_map_of_mem _ hg)
  rintro h _ ⟨g,hg,rfl⟩
  exact h g hg

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {p q : ∀ a, Fin (n a)} {s : ∀ a, List (Perm (n a))}

theorem fin_bit (hp : Num Γ (fun a => (p a).val)) (hq : Num Γ (fun a => (q a).val)) :
    Num Γ (fun a => Image.bit (p a = q a)) := by
  apply (hp.iteEq hq (Num.const _ 1) (Num.const _ 0)).congr
  intro a
  by_cases h : p a = q a <;> simp [Image.bit,Fin.val_inj,h]

theorem stab_word (hn : Num Γ n) (hs : PermList Γ s)
    (hp : Num Γ (fun a => (p a).val)) :
    PermList Γ (fun a => Sift.stabilizerList (RightAction.ofPerm (MonoidHom.id (Perm (n a))))
      (p a) (s a)) := by
  have hv : PermList Γ (fun a => (s a).map (plain (n a)).act) :=
    Word.congr hs (fun a => congrArg (Codec.permutation _).list.put (plain_list _ _).symm)
  apply Word.congr (Atom.Probe.stabilizer (fun a => plain (n a)) s p hn hv hp)
  intro a
  dsimp only
  exact congrArg (Codec.permutation _).list.put (plain_list (n a) _)

theorem fixed_word (hn : Num Γ n) (hs : PermList Γ s)
    (hq : Num Γ (fun a => (q a).val)) :
    Num Γ (fun a => Image.bit (∀ g ∈ s a, g (q a) = q a)) := by
  let k := fun a => (s a).length
  have hq' := hq.liftFin k
  have he := (hs.entries hn).apply (j := fun z => q z.1) hq'
  have h := bit_not (fin_bit (α := Σ a, Fin (k a)) (n := fun z => n z.1) (p := fun z => (s z.1).get z.2 (q z.1))
    (q := fun z => q z.1) he hq')
  apply (noneFin hs.count (p := fun a j => ¬(s a).get j (q a) = q a) h).congr
  intro a
  apply congrArg Image.bit
  apply propext
  simp only [not_not]
  constructor
  · intro u g hg
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hg
    exact u j
  exact fun u j => u _ (List.get_mem _ _)

theorem fixes_word (hn : Num Γ n) (hs : PermList Γ s)
    (hp : Num Γ (fun a => (p a).val)) (hq : Num Γ (fun a => (q a).val)) :
    Num Γ (fun a => Image.bit (Names.fixes (MonoidHom.id (Perm (n a))) (s a)
      (p a) (q a) = true)) := by
  apply (fixed_word (q := q) hn (stab_word (p := p) hn hs hp) hq).congr
  intro a
  simp only [Names.fixes,List.all_eq_true,decide_eq_true_eq,MonoidHom.id_apply]

theorem both_word (hn : Num Γ n) (hs : PermList Γ s)
    (hp : Num Γ (fun a => (p a).val)) (hq : Num Γ (fun a => (q a).val)) :
    Num Γ (fun a => Image.bit (Names.both (MonoidHom.id (Perm (n a))) (s a)
      (p a) (q a) = true)) := by
  apply (bit_and (fixes_word (p := p) (q := q) hn hs hp hq)
    (fixes_word (p := q) (q := p) hn hs hq hp)).congr
  intro a
  rw [Names.both,Bool.and_eq_true]

end GI.RAM.Quartic.Aligned.Common
