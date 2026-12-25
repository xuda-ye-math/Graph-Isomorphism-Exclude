module

public import Isomorphism.First.Quartic.Projection.Wide.Adjusted
public import Isomorphism.First.Quartic.Diagonal.Square
public import GITheory.Bound.Cyclic.Paired

@[expose] public section

/-!
# Recovering the correlated pairs in their original input order

Each output generator of the ordinary solver is adjusted independently
on both sides. Synchronized pairs precede the two independent kernel
lists. Representatives additionally translate by the original coset.
-/

namespace GI.RAM.QuarticProjection.Wide.Joint

open GI.Faithful Formula First First.Image ShortRead

variable {α : Type} {Γ : Context α} {G : α → Type} [∀ a, Group (G a)] {n : α → ℕ}
    (u : ∀ a, G a →* Perm (n a)) (hu : ∀ a, Function.Injective (u a))
    (l : ∀ a, List (G a)) (hn : Num Γ n)
    (hl : PermList Γ (fun a => (l a).map (u a)))

include hu hn hl

theorem pickList (s ys : ∀ a, List (G a))
    (hs : PermList Γ (fun a => (s a).map (u a)))
    (hy : PermList Γ (fun a => (ys a).map (u a))) :
    PermList Γ (fun a => (ys a).map fun y => u a (Adjust.pick (l a) (s a)
      (RightAction.ofPerm (u a)) (List.finRange (n a)) y)) := by
  let k := fun a => (ys a).length
  apply Atom.Probe.mapTables (l := ys) (n := n) (fun a y => u a (Adjust.pick (l a) (s a)
    (RightAction.ofPerm (u a)) (List.finRange (n a)) y))
    (Atom.Probe.count (l := ys) (f := fun a => u a) hy)
  exact pick (G := fun z : Σ a, Fin (k a) => G z.1)
    (fun z => u z.1) (fun z => hu z.1) (fun z => s z.1) (fun z => l z.1)
    (hn.liftFin k) (hs.liftFin k) (hl.liftFin k) (fun z => (ys z.1).get z.2)
    (Atom.Probe.entries (l := ys) (f := fun a => u a) hy hn)

theorem translated (x : ∀ a, GeneratorCoset (G a)) (y : ∀ a, G a)
    (hs : PermList Γ (fun a => (x a).generators.map (u a)))
    (hx : Scan.Table Γ (fun a => u a (x a).rep))
    (hy : Scan.Table Γ (fun a => u a (y a))) :
    Scan.Table Γ (fun a => u a (Adjust.representative (l a) (x a)
      (RightAction.ofPerm (u a)) (List.finRange (n a)) (y a))) := by
  let z := fun a => y a * (x a).rep⁻¹
  have hz : Scan.Table Γ (fun a => u a (z a)) := by
    apply Word.congr (hy.mul (hx.inv hn) hn)
    intro a
    simp only [z,map_mul,map_inv]
  have h := pick u hu (fun a => (x a).generators) l hn hs hl z hz
  apply Word.congr (h.mul hx hn)
  intro a
  simp only [Adjust.representative,map_mul,z]

theorem liftPair (x y z : ∀ a, GeneratorCoset (G a))
    (hx : Word Γ (fun a => Pullback.coset (u a) (x a)))
    (hy : Word Γ (fun a => Pullback.coset (u a) (y a)))
    (hz : Word Γ (fun a => Pullback.coset (u a) (z a))) :
    Word Γ (fun a => Pullback.coset (Wreath.square (u a))
      (Adjust.liftPair (l a) (x a) (y a) (RightAction.ofPerm (u a)) (List.finRange (n a))
        (z a))) := by
  obtain ⟨gx,rx⟩ := Pullback.parts u x hn hx
  obtain ⟨gy,ry⟩ := Pullback.parts u y hn hy
  obtain ⟨gz,rz⟩ := Pullback.parts u z hn hz
  let p := fun (b : ∀ a, GeneratorCoset (G a)) a =>
    Adjust.pick (l a) (b a).generators (RightAction.ofPerm (u a)) (List.finRange (n a))
  let k := fun (b : ∀ a, GeneratorCoset (G a)) a =>
    Adjust.kernel (l a) (b a).generators (RightAction.ofPerm (u a)) (List.finRange (n a))
  let xs := fun a => (x a).generators
  let ys := fun a => (y a).generators
  let zs := fun a => (z a).generators
  have lifts := Diagonal.synchronized u hn zs (p x) (p y)
    (pickList u hu l hn hl xs zs gx gz) (pickList u hu l hn hl ys zs gy gz)
  have kernels := Diagonal.product u hn (k x) (k y)
    (restricted u hu xs l hn gx hl) (restricted u hu ys l hn gy hl)
  have rep := block_table hn hn
    (translated u hu l hn hl x (fun a => (z a).rep) gx rx rz)
    (translated u hu l hn hl y (fun a => (z a).rep) gy ry rz)
  apply (Word.append (lifts.append kernels) rep).congr
  intro a
  simp only [Pullback.coset,Payload.cosetCodec,Codec.pair,Codec.via,
    GeneratorCoset.project,Adjust.liftPair,List.map_append,List.map_map,Function.comp_def]
  rfl

end GI.RAM.QuarticProjection.Wide.Joint
