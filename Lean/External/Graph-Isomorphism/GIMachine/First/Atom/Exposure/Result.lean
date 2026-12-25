module

public import GIMachine.First.Atom.Exposure.Bottom

@[expose] public section

/-!
# From a faithful atom computation to a bottom-section finder

Compress the visible generators once and invoke the faithful
routine on the singleton-orbit domain. The returned permutation
is exactly the one chosen by the original exposure algorithm.
-/

namespace GI.RAM.First.Atom.Exposure

open Formula GI.Tables.Fixed

variable (h : FaithfulComputer)

include h in
theorem compute {α : Type} {Γ : Context α} (u : α → Data)
    (hn : Num Γ (fun a => (u a).n))
    (hs : Image.PermList Γ (fun a => (u a).s.map (u a).D.ρ.toPerm)) :
    Scan.Table Γ (fun a => (u a).D.ρ.toPerm (chosen (u a))) := by
  have hg : Image.PermList Γ (fun a => (u a).model.gens.map (u a).view.act) := by
    apply Word.congr (hs.compressed hn)
    exact fun a => congrArg (Codec.permutation (u a).n).list.put (u a).generators.symm
  have result := h (fun a => (u a).view) (fun a => (u a).model.gens)
    (fun a => (u a).model.generated) hn hg
  apply Word.congr result
  exact fun a => congrArg (Codec.permutation (u a).n).put (u a).result.symm

include h in
theorem strict {α : Type} {Γ : Context α} {d k : α → ℕ}
    (x : ∀ a, ImageTask (d a) (k a)) (U : ∀ a, Node (x a))
    (ht : ∀ a, (Node.bot (x a)).group < (U a).group)
    (hn : Num Γ (fun a => (x a).b))
    (hg : Image.PermList Γ (fun a => (U a).gens.map (x a).P.subtype)) :
    Scan.Table Γ (fun a => ((Node.bot (x a)).findAtom (U a) (ht a)).elem.val) := by
  let u := fun a => bottom (U a) (ht a)
  have hs : Image.PermList Γ (fun a => (u a).s.map (u a).D.ρ.toPerm) := by
    apply Word.congr hg
    exact fun a => congrArg (Codec.permutation (x a).b).list.put
      (bottom_generators (U a) (ht a)).symm
  apply Word.congr (compute h u hn hs)
  exact fun a => congrArg (Codec.permutation (x a).b).put (bottom_result _ _)

include h in
theorem finder : Finder where
  find x U ht := strict h x U (fun a => (ht a).strict)

end GI.RAM.First.Atom.Exposure
