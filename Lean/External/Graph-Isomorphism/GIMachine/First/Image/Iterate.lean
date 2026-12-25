module

public import GIMachine.First.Image.Next

@[expose] public section

/-!
# Iterating the splitter on visible lists

The stored state is just one counted list of permutations. Its length
bound follows from the node invariant, independently of the iteration
counter and of the number of recursive levels already traversed.
-/

namespace GI.RAM.First.Image

open Formula Tables Tables.Fixed

variable {d k : ℕ} {x : ImageTask d k}

def cursorCode (c : Cursor x) :=
  (Codec.permutation x.b).list.put (c.upper.gens.map x.P.subtype)

theorem cursor_bound (c : Cursor x) : (cursorCode c).length ≤ capacity x.b := by
  have h : (c.upper.gens.map x.P.subtype).length ≤ x.b*x.b := by
    rw [List.length_map, ← pow_two]
    exact c.upper.length
  apply ((Codec.permutation x.b).list_length_le _ ((x.b+1)*(x.b+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact Size.permutation le_rfl g

def splitter (r t : Rates) (d k : ℕ) := (AtomSearch.search r d k).splitter t

def path (r t : Rates) (x : ImageTask d k) (i : ℕ) := walk (splitter r t d k) x i

theorem path_succ (r t : Rates) (x : ImageTask d k) (i : ℕ) :
    (path r t x (i+1)).upper =
      response r t (path r t x i).upper (path r t x i).strict := by
  rw [path,walk,Function.iterate_succ_apply']
  rfl

variable {α : Type} {Γ : Context α} {D K : α → ℕ}
    {X : (a : α) → ImageTask (D a) (K a)}

theorem Data.path_step (h : Data Γ X) (hf : First.Atom.Finder) (r t : α → Rates)
    (i : α → ℕ) (prev : Word Γ (fun a => cursorCode (path (r a) (t a) (X a) (i a)))) :
    Word Γ (fun a => cursorCode (path (r a) (t a) (X a) (i a+1))) := by
  let c := fun a => path (r a) (t a) (X a) (i a)
  have run := h.next (U := fun a => (c a).upper) prev hf r t (fun a => (c a).strict)
  exact given_congr (V := fun a => (path (r a) (t a) (X a) (i a+1)).upper) run
    (fun a => path_succ (r a) (t a) (X a) (i a))

theorem Data.path_word (h : Data Γ X) (hf : First.Atom.Finder) (r t : α → Rates) :
    Word Γ (fun a => cursorCode (path (r a) (t a) (X a) ((X a).b*(X a).b+1))) := by
  let v := fun a i => cursorCode (path (r a) (t a) (X a) i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have hd : Data Δ (fun z => X z.1) :=
    ⟨h.size.pull Prod.fst some (fun _ _ => rfl), h.bound.pull Prod.fst some (fun _ _ => rfl),
      Word.pull h.ambient Prod.fst some (fun _ _ => rfl)⟩
  have hs := hd.path_step hf (fun z => r z.1) (fun z => t z.1) Prod.snd (Word.input Δ none)
  have q := h.size.mul h.size
  have w := h.size.add (Num.const _ 1)
  have lim := q.add (Num.const _ 1)
  exact Word.iterate (v := v) h.ambient lim hs (lim.add (q.mul (w.mul w)))
    (fun _ _ _ => cursor_bound _)

theorem Data.first (h : Data Γ X) (hf : First.Atom.Finder) (r t : α → Rates) :
    Visible Γ X (fun a => ((splitter (r a) (t a) (D a) (K a)).finder.choose (X a)).1.gens) := by
  apply (h.path_word hf r t).congr
  intro a
  simp only [cursorCode,path,terminal]

end GI.RAM.First.Image
