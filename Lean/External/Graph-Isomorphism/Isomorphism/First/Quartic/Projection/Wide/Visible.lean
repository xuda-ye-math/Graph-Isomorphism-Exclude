module

public import Isomorphism.First.Quartic.Projection.Wide.Read
public import Isomorphism.First.Quartic.Projection.Wide.FiberSize
public import Isomorphism.First.Quartic.Projection.Listed.Visible

@[expose] public section

/-!
# Visible inputs for an affine equality test

The original packet supplies the generators for the affine anchor test.
The order of the visible image determines the exact cardinality of
the marked domain. The cap also bounds the number of slot subsets.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image

variable {α : Type} {Γ : Context α} {d j B : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem visible (p : ShortRead.Packet Γ (fun a => (t a).packet))
    (hj : Num Γ j) (hp : ∀ a, 0 < j a) (hb : Num Γ B) (hbound : ∀ a, 2^(t a).q ≤ B a) :
    Listed.Visible Γ (fun a => model (t a) (j a) (hp a)) := by
  let M := fun a => model (t a) (j a) (hp a)
  have hs : Num Γ (fun a => (t a).J.degree) := p.degree
  have hq : Num Γ (fun a => (t a).q) := p.blocks
  have hn : Num Γ (fun a => (t a).points) := hq.add (hq.mul hs)
  have h₁ := relations (d := d) (j := j) (J := fun a => (t a).J) hs p.lifts p.rels hj
  have h₂ := fiber_order (d := d) (j := j) (J := fun a => (t a).J) hs p.lifts p.rels hj hp
  have hy : Num Γ (fun a => Fintype.card (M a).Y) :=
    ((hn.add hn).add (hq.mul (h₂.mul h₂))).congr fun a => (card _ _ (hp a)).symm
  refine ⟨hn.add hn,hq,hy,⟨B,hb,hbound⟩,
    Listed.Spread.visible M (fun a => outer (t a) _ (hp a)) hq,?_⟩
  intro β Δ e inc i hi γ Θ f r he g h hg hh
  let a := fun c => e (f c)
  let port := fun z => r (inc.port z)
  have incl (z : Γ.Key) (c : γ) : Θ.val (port z) c = Γ.val z (a c) :=
    (he (inc.port z) c).trans (inc.value z (f c))
  exact read_anchor (d := fun c => d (a c)) (t := fun c => t (a c))
    (i := fun c => i (f c)) (j := fun c => j (a c)) (fun c => hp (a c))
    (hq.pull a port incl) (hs.pull a port incl) (hi.pull f r he)
    (Word.pull p.lifts a port incl) (Word.pull h₁ a port incl) g h hg hh

end GI.RAM.QuarticProjection.Wide
