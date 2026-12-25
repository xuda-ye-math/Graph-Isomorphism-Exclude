module

public import GIMachine.First.Atom.Strip.Iterate
public import GIMachine.First.Atom.Pointwise.Filter
public import GIMachine.First.Atom.Pointwise.Points
public import GIMachine.First.Atom.Probe.Orbit

@[expose] public section

/-!
# Prefix residuals in the original stabilizer chain

At index i the generator list used by strip is the subsequence
of the original list that fixes the first i points. Recomputing
this subsequence from the original input avoids storing a variable
chain in the loop state.
-/

namespace GI.RAM.First.Atom.Strip

open Formula

theorem snoc (v : View) (s : List v.G) (xs : List v.X) (g : v.G) (x : v.X) :
    Sift.strip v.D.ρ (xs ++ [x]) s g = Sift.residual v.D.ρ x
      (Sift.orbitReps v.D.ρ x (Sift.fixMany v.D.ρ xs s)) (Sift.strip v.D.ρ xs s g) := by
  induction xs generalizing s g with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,Sift.strip,Sift.fixMany]
    exact ih _ _

def part (v : View) (s : List v.G) (xs : List v.X) (g : v.G) (i : ℕ) :=
  Sift.strip v.D.ρ (xs.take i) s g

theorem part_next (v : View) (s : List v.G) (xs : List v.X) (g : v.G) (i : Fin xs.length) :
    part v s xs g (i.val+1) = Sift.residual v.D.ρ (xs.get i)
      (Sift.orbitReps v.D.ρ (xs.get i) (Sift.fixMany v.D.ρ (xs.take i.val) s))
        (part v s xs g i.val) := by
  rw [part,List.take_succ_eq_append_getElem i.isLt,snoc]
  rfl

variable {α : Type} {Γ : Context α}

theorem iterate (v : α → View) (N : α → ℕ) (u : ∀ a, ℕ → (v a).G)
    (hn : Num Γ (fun a => (v a).n)) (hN : Num Γ N)
    (h0 : Scan.Table Γ (fun a => (v a).act (u a 0)))
    (hstep : Scan.Table ((Γ.bindFin N).adjoin (fun z =>
      (Codec.permutation (v z.1).n).put ((v z.1).act (u z.1 z.2.val))))
      (fun z => (v z.1).act (u z.1 (z.2.val+1)))) :
    Scan.Table Γ (fun a => (v a).act (u a (N a))) := by
  let w := fun a i => (Codec.permutation (v a).n).put ((v a).act (u a i))
  have b := hn.add (Num.const _ 1)
  exact Word.iterateFin (v := w) h0 hN hstep (b.add (hn.mul b))
    (fun _ _ _ => Codec.permutation_length_le _)

theorem orbitAt (v : α → View) (s : ∀ a, List (v a).G) (xs : ∀ a, List (v a).X)
    (i : ∀ a, Fin (xs a).length)
    (hn : Num Γ (fun a => (v a).n)) (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun x => ((v a).e x).val)))
    (hi : Num Γ (fun a => (i a).val)) :
    Image.PermList Γ (fun a => (Sift.orbitReps (v a).D.ρ ((xs a).get (i a))
      (Sift.fixMany (v a).D.ρ ((xs a).take (i a).val) (s a))).map (v a).act) :=
  Probe.orbit v (fun a => Sift.fixMany (v a).D.ρ ((xs a).take (i a).val) (s a))
    (fun a => (xs a).get (i a)) hn
    (Pointwise.fixMany v s (fun a => (xs a).take (i a).val) hn hs
      (Pointwise.take_word v xs _ hx hi))
    (Pointwise.get_num v xs i hx hi)

end GI.RAM.First.Atom.Strip
