module

public import GIE.Cores.Growth

@[expose] public section

/-! # Equivariance at every step, including the last successful small step -/

noncomputable section
namespace GIE.Cores

open GI GIE.Pieces GIE.Boundary GIE.Closure GIE.Saturation Equiv

variable {n b t : ℕ} {A B : Piece n} {x y : Fin n} {p : Maps n}

variable {D : State A} {E : State B}

theorem links (h : A.Iso B p) (x y : Fin n) : link B x y ↔ link A (p x) (p y) := by
  simp only [link,h.inside x,h.inside y]
  exact and_congr_right fun s => and_congr_right fun d => (h.edge x y s d).symm

theorem seeds_map (h : (cut D).Transport (cut E) p) (t : ℕ) :
    MapsTo (seeds t D) (seeds t E) p :=
  fun x => or_congr (h.core x) (invariant h t x)

theorem expand_map (h : (cut D).Transport (cut E) p) (t : ℕ) :
    (cut (expand t D)).Transport (cut (expand t E)) p := by
  have a : A.Iso B p := h.iso
  refine ⟨a,fun x => and_congr (a.inside x) ?_⟩
  exact (equivariant (L := link B) (M := link A) (A := seeds t E) (B := seeds t D) (c := B.inside) (d := A.inside) p (fun y => propext (a.inside y).symm)
    (fun x y => propext (links a x y)) (fun y => (seeds_map h t y).symm) t x).symm

theorem advance_map (h : (cut D).Transport (cut E) p) (b t : ℕ) :
    (cut (advance b t D)).Transport (cut (advance b t E)) p := by
  have e := expand_map h t
  have w : amount (expand t D).val = amount (expand t E).val := e.core.count
  unfold advance
  rw [w]
  split
  · exact e
  · exact h

theorem prior_map (h : A.Iso B p) (b t : ℕ) :
    (cut (prior A b t)).Transport (cut (prior B b t)) p := by
  suffices ∀ j, (cut (rounds (advance b t) (beginAt A) j)).Transport
      (cut (rounds (advance b t) (beginAt B) j)) p from this _
  intro j
  induction j with
  | zero => exact ⟨h,h.mark⟩
  | succ _ ih => exact advance_map ih b t

theorem core_map (h : A.Iso B p) (b t : ℕ) :
    (core A b t).Transport (core B b t) p := expand_map (prior_map h b t) t

end GIE.Cores
