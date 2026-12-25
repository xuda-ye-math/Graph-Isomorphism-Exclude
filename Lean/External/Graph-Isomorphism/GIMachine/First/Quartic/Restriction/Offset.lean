module

public import GIMachine.First.Quartic.Restriction.Unpack
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Translating a fragment position to its source position

The fragment traversal is row-major, including for repeated occurrences
of a representative. An actual position already witnesses a positive
number of representatives.
-/

namespace GI.RAM.First.Quartic.Restriction

variable {I J : Type} (l : List I) (b : List J)

theorem right_pos (i : Fin (l ×ˢ b).length) : 0 < b.length := by
  have h : 0 < (l ×ˢ b).length := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [List.length_product] at h
  exact Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at h; exact Nat.not_lt_zero _ h

def source (i : Fin (l ×ˢ b).length) : Fin l.length :=
  ⟨i.val / b.length, (Nat.div_lt_iff_lt_mul (right_pos l b i)).mpr
    (by rw [← List.length_product]; exact i.isLt)⟩

def position (i : Fin (l ×ˢ b).length) : Fin b.length :=
  ⟨i.val % b.length, Nat.mod_lt _ (right_pos l b i)⟩

theorem source_position (i : Fin (l ×ˢ b).length) :
    (l ×ˢ b).get i = (l.get (source l b i), b.get (position l b i)) := by
  obtain ⟨u,v,hu,h⟩ := split_product l b (source l b i) (position l b i)
  have e : u.length = i.val := by
    rw [hu, source, position]
    exact (congrArg (· + i.val % b.length) (mul_comm _ _)).trans (Nat.div_add_mod _ _)
  have eq := congrArg (fun w : List (I × J) => w[i.val]?) h
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_append_right e.le,e,Nat.sub_self] at eq
  exact Option.some.inj eq

open Formula

section

variable {α : Type} {Γ : Context α} {I J : α → Type} {l : ∀ a, List (I a)}
    {b : ∀ a, List (J a)} {i : ∀ a, Fin (l a ×ˢ b a).length}

theorem source_num (hb : Num Γ (fun a => (b a).length)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (source (l a) (b a) (i a)).val) :=
  Atom.Prime.divide hi hb

theorem position_num (hb : Num Γ (fun a => (b a).length)) (hi : Num Γ (fun a => (i a).val)) :
    Num Γ (fun a => (position (l a) (b a) (i a)).val) :=
  (hi.sub (hb.mul (Atom.Prime.divide hi hb))).congr fun _ => Nat.mod_eq_sub_mul_div.symm

end

end GI.RAM.First.Quartic.Restriction
