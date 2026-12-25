module

public import Isomorphism.LogSquared.QuotientRAM.MapValues

@[expose] public section

/-! # Full forward evaluation from generator-image lifts alone -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

namespace Morphism

open GI.LogSquared.StraightLine GI.Quartic.Large.Linear.Jobs.Transport
variable {α : Type} {Γ : Context α} {n q : α → ℕ}
    {u : ∀ i, Cover (Fin (n i))} {v : ∀ i, Cover (Fin (q i))}
    (f : ∀ i, Morphism (u i) (v i)) (h : Data f Γ)
include h


theorem evaluate (x : ∀ i, (u i).group)
    (hx : Scan.Table Γ (fun i => (u i).group.subtype (x i))) :
    Scan.Table Γ (fun i => (v i).group.subtype ((f i).forward (x i))) := by
  have code := circuit_word h.source.degree h.source.gens hx
  have answer := Evaluate.image_word (fun i => view (v i))
    (fun i => (f i).pairs.map Prod.snd) h.target.degree
    (tables (fun i => (f i).pairs.map Prod.snd) h.images) (p := fun i => script (x i))
    (fun i => (f i).fits (x i)) code
  apply Word.congr answer
  intro i
  simp only [action]
  rfl

omit h

def atInput {k : ℕ} {c : Cover (Fin m)} {d : Cover (Fin k)} (F : Morphism c d)
    (x : c.group) :=
  (Codec.permutation m).put (c.group.subtype x) ++ F.input

structure Point where
  m : ℕ
  k : ℕ
  c : Cover (Fin m)
  d : Cover (Fin k)
  F : Morphism c d
  x : c.group

theorem forward_cost : CoreRAM.Polynomial (fun z : Point => atInput z.F z.x)
    (fun z => (Codec.permutation z.k).put (z.d.group.subtype (z.F.forward z.x))) := by
  apply CoreRAM.polynomial
  intro α Γ e w
  unfold atInput at w
  obtain ⟨a,b⟩ := Cursor.cut (fun i => Cursor.perm (e i).m)
    (x := fun i => (e i).c.group.subtype (e i).x) w
  exact evaluate (fun i => (e i).F) (parse _ b) (fun i => (e i).x) a

theorem forward_program :
    ∃ (p : RAM.Program) (b : ℕ), ∀ (m k : ℕ) (c : Cover (Fin m)) (d : Cover (Fin k))
      (F : Morphism c d) (x : c.group),
      ∃ y : d.group, d.project y = F.map (c.project x) ∧
        RunsIn p (F.atInput x) ((Codec.permutation k).put (d.group.subtype y))
          (((F.atInput x).length+2)^b) := by
  obtain ⟨p,b,go⟩ := forward_cost
  exact ⟨p,b,fun m k c d F x => ⟨_,F.maps x,go ⟨m,k,c,d,F,x⟩⟩⟩

end Morphism

end GI.LogSquared.QuotientChief
end
