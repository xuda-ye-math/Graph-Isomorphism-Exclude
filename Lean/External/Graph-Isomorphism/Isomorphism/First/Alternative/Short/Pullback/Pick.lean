module

public import Isomorphism.First.Alternative.Short.Pullback.Lifts

@[expose] public section

/-!
# Lifting a whole list and its representative

A subgroup lift is applied independently at each generator position.
For the representative the paired sift receives the quotient of the
requested element by the original image representative.
-/

namespace GI.RAM.ShortRead.Pullback

open Formula First GI.Faithful

variable {α : Type} {Γ : Context α}
    {G H : α → Type} [∀ a, Group (G a)] [∀ a, Group (H a)]
    {m n : α → ℕ} (u : ∀ a, G a →* Perm (m a)) (v : ∀ a, H a →* Perm (n a))
    (hu : ∀ a, Function.Injective (u a)) (hv : ∀ a, Function.Injective (v a))
    (f : ∀ a, G a →* H a) (s : ∀ a, List (G a))
    (hm : Num Γ m) (hn : Num Γ n)
    (hsrc : Image.PermList Γ (fun a => (s a).map (u a)))
    (htgt : Image.PermList Γ (fun a => (s a).map ((v a).comp (f a))))

include hm hn hsrc htgt

theorem pickList (xs : ∀ a, List (H a))
    (hxs : Image.PermList Γ (fun a => (xs a).map (v a))) :
    Image.PermList Γ (fun a => (xs a).map fun x =>
      u a ((Lifts.compute (u a) (v a) (hu a) (hv a) (f a) (s a)).pick x)) := by
  let k := fun a => (xs a).length
  apply Atom.Probe.mapTables (l := xs) (n := m) (fun a x =>
    u a ((Lifts.compute (u a) (v a) (hu a) (hv a) (f a) (s a)).pick x))
    (Atom.Probe.count (l := xs) (f := fun a => v a) hxs)
  exact preimage (G := fun z : Σ a, Fin (k a) => G z.1) (H := fun z => H z.1)
    (fun z => u z.1) (fun z => v z.1) (fun z => hu z.1) (fun z => hv z.1)
    (fun z => f z.1) (fun z => s z.1) (hm.liftFin k) (hn.liftFin k)
    (hsrc.liftFin k) (htgt.liftFin k) (fun z => (xs z.1).get z.2)
    (Atom.Probe.entries (l := xs) (f := fun a => v a) hxs hn)

theorem representative (x : ∀ a, G a) (y : ∀ a, H a)
    (hx : Scan.Table Γ (fun a => u a (x a)))
    (hfx : Scan.Table Γ (fun a => v a (f a (x a))))
    (hy : Scan.Table Γ (fun a => v a (y a))) :
    Scan.Table Γ (fun a => u a ((Lifts.compute (u a) (v a) (hu a) (hv a)
      (f a) (s a)).representative (x a) (y a))) := by
  let z := fun a => y a * (f a (x a))⁻¹
  have hz : Scan.Table Γ (fun a => v a (z a)) := by
    apply Word.congr (hy.mul (hfx.inv hn) hn)
    intro a
    simp only [z,map_mul,map_inv]
  have h := preimage u v hu hv f s hm hn hsrc htgt z hz
  apply Word.congr (h.mul hx hm)
  intro a
  simp only [Lifts.representative,Lifts.compute,map_mul,z]

end GI.RAM.ShortRead.Pullback
