module

public import GIMachine.First.Atom.Strip
public import GIMachine.First.Atom.Strong.Domain

@[expose] public section

/-!
# Recovering the exact ordered lift

The original strong-list construction processes all points of the
prefix followed by all points of the remaining base. Only the prefix
is stripped before the residual is inverted and applied.
-/

namespace GI.RAM.First.Atom.Recover

open Formula

variable {α : Type} {Γ : Context α} (v : α → View)
    (s : ∀ a, List (v a).G) (xs ys : ∀ a, List (v a).X) (g : ∀ a, (v a).G)

theorem recover (hn : Num Γ (fun a => (v a).n))
    (hs : Image.PermList Γ (fun a => (s a).map (v a).act))
    (hx : Word Γ (fun a => Codec.nat.list.put ((xs a).map fun i => ((v a).e i).val)))
    (hy : Word Γ (fun a => Codec.nat.list.put ((ys a).map fun i => ((v a).e i).val)))
    (hg : Scan.Table Γ (fun a => (v a).act (g a))) :
    Scan.Table Γ (fun a => (v a).act (Sift.recover (v a).D.ρ (xs a) (ys a) (s a) (g a))) := by
  have all : Word Γ (fun a => Codec.nat.list.put
      ((xs a ++ ys a).map fun i => ((v a).e i).val)) :=
    (Pointwise.concat hx hy).congr (fun a => by rw [List.map_append])
  have strong := Strong.strongList v s (fun a => xs a ++ ys a) hn hs all
  have residual := Strip.strip v (fun a => Sift.strongList (v a).D.ρ (xs a ++ ys a) (s a))
    xs g hn strong hx hg
  apply Word.congr ((residual.inv hn).mul hg hn)
  intro a
  simp only [Sift.recover,map_mul,map_inv]

end GI.RAM.First.Atom.Recover
