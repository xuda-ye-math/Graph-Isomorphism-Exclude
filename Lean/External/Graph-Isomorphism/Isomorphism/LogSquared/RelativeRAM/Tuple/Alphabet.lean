module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Restrict

@[expose] public section

/-! # Separating auxiliary fixed points from the projected point action -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {d : α → Presentation} {u : α → Format} {m : α → ℕ}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

structure Alphabet (p : Presentation) where
  X : Type
  dec : DecidableEq X
  code : X → Bits
  u : Star.Listing X
  m : ℕ
  σ : RightAction p.G X

attribute [instance] Alphabet.dec

structure Known (Γ : Formula.Context α) (d : α → Presentation)
    (b : ∀ i, Alphabet (d i)) : Prop where
  trials : Archive.Visible Γ (fun i => TuplePlay.pack (b i).code)
    (fun i => options (b i).u.elements (b i).m)
  fixes : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (j : ∀ z, Fin (d (e z)).n), Num Δ (fun z => (j z).val) →
    ∀ x : ∀ z, (b (e z)).X, Word Δ (fun z => (b (e z)).code (x z)) →
      Num Δ (fun z => bit ((b (e z)).σ.act (x z) ((d (e z)).rows.get (j z)) = x z))

def run (p : Presentation) (b : Alphabet p) (B E n : ℕ)
    (ρ : RightAction p.G (Fin n)) (i : Fin n) : Quest :=
  ⟨p,b.X,b.dec,b.code,b.u,b.m,B,E,n,ρ,i,b.σ⟩

theorem available {b : ∀ i, Alphabet (d i)} (k : Known Γ d b)
    {B E n : α → ℕ} (ρ : ∀ i, RightAction (d i).G (Fin (n i))) (x : ∀ i, Fin (n i))
    (h : Num Γ (fun i => (d i).n)) (hw : Num Γ B) (he : Num Γ E)
    (pt : Num (Γ.bindFin fun i => (d i).n)
      (fun z => bit ((d z.1).rows.get z.2 ∈ (ρ z.1).stabilizer (x z.1)))) :
    Available Γ (fun i => run (d i) (b i) (B i) (E i) (n i) (ρ i) (x i)) :=
  ⟨h,hw,he,k.trials,pt,k.fixes⟩

set_option exponentiation.threshold 40008 in
abbrev quest (z : Tag) (p : Presentation) (b : Alphabet p) (f : p.G →* (target z).G) :=
  run p b (RelativeClassPlay.cap z) (z.k ^ 40008) z.k ((action z).comap f) z.S.point

theorem map_core {a : α → Deck} {n B E : α → ℕ} (w : Ready Γ a)
    (v : CoordinateTable Γ u m d r) (e : ∀ i, Decoded (a i).all (d i).table)
    {b : ∀ i, Alphabet (d i)} (k : Known Γ d b)
    (ρ : ∀ i, RightAction (d i).G (Fin (n i))) (x : ∀ i, Fin (n i))
    (hw : Num Γ B) (he : Num Γ E)
    (pt : Num (Γ.bindFin fun i => (d i).n)
      (fun z => bit ((d z.1).rows.get z.2 ∈ (ρ z.1).stabilizer (x z.1)))) :
    Mapped Γ (fun i => run (d i) (b i) (B i) (E i) (n i) (ρ i) (x i)) a
      (fun i => (e i).readout) :=
  ⟨available k ρ x v.rows.count hw he pt,w,image_entries w v e⟩

set_option exponentiation.threshold 40008 in
theorem mapped (s : Site Γ t) (v : CoordinateTable Γ u m d r)
    (e : ∀ i, Decoded (target (t i)).all (d i).table) {b : ∀ i, Alphabet (d i)}
    (k : Known Γ d b) :
    Mapped Γ (fun i => quest (t i) (d i) (b i) (e i).readout) (fun i => target (t i))
      (fun i => (e i).readout) :=
  map_core (target_ready s) v e k (n := fun i => (t i).k)
    (fun i => (action (t i)).comap (e i).readout)
    (fun i => (t i).S.point) s.width (local_limit s) (point_test s v e)

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end
