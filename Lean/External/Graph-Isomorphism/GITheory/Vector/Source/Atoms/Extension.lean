module

public import GITheory.Vector.Source.Atoms.Formal

@[expose] public section

/-!
# Explicit extension of the atom permutations

Extend the union permutation by the identity. A transposition on the
complement, if one exists, can change its sign without disturbing any
atom. A complete list of letters suffices to find this transposition.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [DecidableEq Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) (xs : List Ω)

def plain (a : Ambient B) : Perm Ω :=
  Perm.ofSubtype ((unionEquiv B).permCongr (Perm.sigmaCongrRight a.1))

theorem plain_atom (a : Ambient B) (c : Color) (x : Atom B c) :
    plain B a x.val = (a.1 c x).val := by
  change plain B a ((unionEquiv B) ⟨c,x⟩).val = _
  rw [plain,Perm.ofSubtype_apply_coe,permCongr_apply,symm_apply_apply]
  rfl

theorem plain_out (a : Ambient B) (x : Ω) (hx : x ∉ letters B) : plain B a x = x :=
  Perm.ofSubtype_apply_of_not_mem _ hx

theorem plain_preserves (a : Ambient B) (x : Ω) : pattern B (plain B a x) = pattern B x := by
  by_cases h : x ∈ letters B
  · let c : Color := ⟨pattern B x,(mem_letters B x).mp h⟩
    rw [show plain B a x = _ from plain_atom B a c ⟨x,rfl⟩]
    exact (a.1 c ⟨x,rfl⟩).property
  rw [plain_out B a x h]

def pair : Option (Ω × Ω) :=
  (xs.product xs).find? fun p => decide (p.1 ∉ letters B ∧ p.2 ∉ letters B ∧ p.1 ≠ p.2)

theorem pair_spec {x y : Ω} (h : pair B xs = some (x,y)) :
    x ∉ letters B ∧ y ∉ letters B ∧ x ≠ y := by
  have he := List.find?_some h
  exact of_decide_eq_true he

theorem no_pair (hxs : ∀ x, x ∈ xs) (h : pair B xs = none)
    {x y : Ω} (hx : x ∉ letters B) (hy : y ∉ letters B) : x = y := by
  by_contra hn
  exact List.find?_eq_none.mp h (x,y) (List.mem_product.mpr ⟨hxs x,hxs y⟩)
    (decide_eq_true ⟨hx,hy,hn⟩)

def flip : Perm Ω :=
  match pair B xs with
  | none => 1
  | some (x,y) => swap x y

theorem flip_letters (x : Ω) (hx : x ∈ letters B) : flip B xs x = x := by
  unfold flip
  split
  · rfl
  · rename_i a b hp
    obtain ⟨ha,hb,_⟩ := pair_spec B xs hp
    exact swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => hb (h ▸ hx))

theorem flip_preserves (x : Ω) : pattern B (flip B xs x) = pattern B x := by
  by_cases h : x ∈ letters B
  · rw [flip_letters B xs x h]
  have hf : flip B xs x ∉ letters B := fun hy =>
    h ((show flip B xs x = x from (flip B xs).injective (flip_letters B xs _ hy)) ▸ hy)
  exact (not_not.mp (mt (mem_letters B _).mpr hf)).trans
    (not_not.mp (mt (mem_letters B _).mpr h)).symm

variable [Fintype Ω]

instance formalDec : DecidableEq (formal B J) := fun g h =>
  decidable_of_iff ((∀ c x, g.val.1 c x = h.val.1 c x) ∧ g.val.2 = h.val.2)
    ⟨fun he => Subtype.ext (Prod.ext (funext fun c => Perm.ext (he.1 c)) he.2),
      by rintro rfl; exact ⟨fun _ _ => rfl,rfl⟩⟩

theorem plain_read (g : stabilizer B J) (x : Ω) (hx : x ∈ letters B) :
    plain B (read B J g) x = g.val x := by
  let c : Color := ⟨pattern B x,(mem_letters B _).mp hx⟩
  exact plain_atom B (read B J g) c ⟨x,rfl⟩

theorem flip_sign (hxs : ∀ x, x ∈ xs) (a : formal B J)
    (h : Perm.sign (plain B a.val) ≠ a.val.2) : Perm.sign (flip B xs) = -1 := by
  unfold flip
  split
  · rename_i hp
    obtain ⟨a,g,rfl⟩ := a
    have he : plain B (read B J g) = g.val := by
      apply Perm.ext
      intro x
      by_cases hx : x ∈ letters B
      · exact plain_read B J g x hx
      have hy : g.val x ∉ letters B := by
        rw [mem_letters,g.property.2 x,← mem_letters]
        exact hx
      exact (plain_out B _ x hx).trans (no_pair B xs hxs hp hx hy)
    exact False.elim (h (congrArg Perm.sign he))
  · rename_i x y hp
    exact Perm.sign_swap (pair_spec B xs hp).2.2

end GI.Vector.Source.Atoms
