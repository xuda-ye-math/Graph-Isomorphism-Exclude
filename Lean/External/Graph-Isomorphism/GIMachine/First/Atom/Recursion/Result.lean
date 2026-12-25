module

public import GIMachine.First.Atom.Recursion.Forward
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Returning along a bounded chain of requests

Store the current depth followed by its response. To return one level,
replay the descending step from the original request to the preceding
depth. At depth zero the state stays fixed. This gives two nested
bounded iterations without a register for each recursive level.
-/

namespace GI.RAM.First.Atom.Recursion.Driver

open Formula

variable {J : Type 1} (D : Driver J)

def frame (x : J) (i : ℕ) := Codec.nat.put i ++ D.response (D.go x i)

theorem frame_bound (x : J) (i : ℕ) :
    (D.frame x (D.rank x - i)).length ≤ D.rank x + 1 + D.cap x := by
  rw [frame, List.length_append, Codec.nat_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.sub_le _ _) _)
    ((D.smallOut _).trans (D.cap_le _ _))

variable {α : Type} {Γ : Context α} (x : α → J) {k : α → ℕ}

theorem read (h : Word Γ (fun a => D.frame (x a) (k a))) :
    Word Γ (fun a => D.response (D.go (x a) (k a))) :=
  (h.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)

theorem previous (hx : Word Γ (fun a => D.request (x a)))
    (hc : Num Γ (fun a => D.cap (x a)))
    (h : Word Γ (fun a => D.frame (x a) (k a))) :
    Word Γ (fun a => D.frame (x a) (k a - 1)) := by
  have hk : Num Γ k := h.headField.congr (fun _ => field_zero _ _)
  refine Image.cases_word (Image.bit_isZero hk) ?_ ?_
  · let e := @Subtype.val α (fun a => k a = 0)
    apply (h.reindex e).congr
    intro a
    change D.frame (x a.val) (k a.val) = _
    rw [a.property]
  · let e := @Subtype.val α (fun a => ¬k a = 0)
    let y := fun a => D.go (x (e a)) (k (e a) - 1)
    have hi := hk.sub (Num.const Γ 1)
    have req := (D.forward x hx hc hi).reindex e
    have child : Word (Γ.reindex e) (fun a => D.response (D.next (y a))) := by
      apply ((D.read x h).reindex e).congr
      intro a
      change D.response (D.go (x a.val) (k a.val)) =
        D.response (D.go (x a.val) (k a.val - 1 + 1))
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero a.property)]
    exact (hi.reindex e).put.append (D.up y req child)

theorem compute (hx : Word Γ (fun a => D.request (x a)))
    (hn : Num Γ (fun a => D.rank (x a))) (hc : Num Γ (fun a => D.cap (x a))) :
    Word Γ (fun a => D.response (x a)) := by
  let w := fun a i => D.frame (x a) (D.rank (x a) - i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have start : Word Γ (fun a => w a 0) := by
    apply hn.put.congr
    intro a
    rw [show w a 0 = D.frame (x a) (D.rank (x a)) from rfl, frame, bottom, List.append_nil]
  have step : Word Δ (fun z => w z.1 (z.2 + 1)) := by
    have h₁ : Word Δ (fun z => D.request (x z.1)) := hx.pull Prod.fst some (fun _ _ => rfl)
    have h₂ : Num Δ (fun z => D.cap (x z.1)) := hc.pull Prod.fst some (fun _ _ => rfl)
    have h₃ : Word Δ (fun z => w z.1 z.2) := Word.input Δ none
    apply (D.previous (fun z => x z.1) (k := fun z => D.rank (x z.1) - z.2) h₁ h₂ h₃).congr
    intro z
    exact congrArg (D.frame (x z.1)) (Nat.sub_sub _ _ _)
  have result := Word.iterate (v := w) start hn step ((hn.add (Num.const _ 1)).add hc)
    (fun a i _ => D.frame_bound (x a) i)
  have final : Word Γ (fun a => D.frame (x a) 0) := by
    apply result.congr
    intro a
    simp only [w, Nat.sub_self]
  exact D.read x (k := fun _ => 0) final

end GI.RAM.First.Atom.Recursion.Driver
