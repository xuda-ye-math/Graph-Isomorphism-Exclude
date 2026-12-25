module

public import GIMachine.First.Wreath.LeftWord

@[expose] public section

/-!
# Exact layout of the short-block request
-/

namespace GI.RAM.First.Blocks

open GI.Tables GI.Faithful Formula

def header (s q : ℕ) := Codec.nat.put s ++ Codec.nat.put q

def save (w : Bits) := header (field w 0) (field w 1)

def ask (w : Bits) :=
  let v := inspect w
  Codec.nat.put (v.arity + v.arity*v.degree) ++ (ambient v ++ (left v ++ right v))

variable {G : Type} [Group G] {n m s q d : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

theorem header_first : field (header s q) 0 = s := field_zero _ _

theorem header_second : field (header s q) 1 = q := by
  rw [header,field_succ]
  have e := field_zero q []
  rwa [List.append_nil] at e

theorem save_eq (v : Data s q) : save v.encode = header s q := by
  rw [save,Data.encode,field_zero,field_succ,field_zero]

theorem ask_eq (R : Numbered d s G) (p : Layer ρ σ) (a : Fin m)
    (c : Fin n → Fin n → Answer G) (u : G) (z : (p.grid a c u).Assignment) :
    ask (aligned R p a c u z).encode = packet R z.coset (p.right R a u) := by
  let v := aligned R p a c u z
  have h : Represents R z v := ⟨rfl,fun _ _ => rfl⟩
  rw [ask,inspect_eq]
  dsimp only
  rw [ambient_exact R v rfl,h.left_eq,right_eq R p a u v rfl rfl]
  rfl

theorem save_word : Word two (fun z => save z.2) :=
  Word.snd.headField.put.append (Word.snd.field (Num.const _ 1)).put

theorem ask_word : Word two (fun z => ask z.1) := by
  have h := readable Word.fst
  exact (h.arity.add (h.arity.mul h.degree)).put.append
    ((ambient_word h).append ((left_word h).append (right_word h)))

end GI.RAM.First.Blocks
