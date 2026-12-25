module

public import GITheory.Group.Wilson.Action.Triangular.Turn

@[expose] public section

/-!
# The strict entries of the sixteen large Ree root groups

Each pair records an output coordinate and an input coordinate
appearing in its displacement. The two support lists are checked
against the actual linear maps. Only comparisons of natural numbers
are required for the sixteen choices of flag.
-/

namespace GI.Wilson.Triangular

open Point

def shortEdges : List (Point × Point) :=
  [(bm4,am4),(bm4,am3),(bm4,bm3),(am4,am3),(am4,bm3),(am3,bm3),
   (am2,bm2),(am2,bp1),(am2,am1),(bm2,bp1),(bm2,am1),(bp1,am1),
   (ap1,bm1),(ap1,bp2),(ap1,ap2),(bm1,bp2),(bm1,ap2),(bp2,ap2),
   (bp3,ap3),(bp3,ap4),(bp3,bp4),(ap3,ap4),(ap3,bp4),(ap4,bp4),
   (m2,m1),(m2,az),(m2,p1),(m2,p2),(m1,az),(m1,p1),(m1,p2),
   (z,p1),(z,p2),(p1,p2)]

def longEdges : List (Point × Point) :=
  [(m4,bm4),(bp4,p4),(bp1,m1),(p1,bm1),(am3,am2),(ap2,ap3),
   (am1,z),(am1,ap1),(az,ap1),(bm2,m2),(m3,m2),
   (bm3,m2),(bm3,bm2),(bm3,m3),(bp2,bp3),(p3,bp3),
   (p2,bp3),(p2,bp2),(p2,p3)]

def rising (r : Point → ℕ) (edges : List (Point × Point)) : Bool :=
  edges.all fun p => decide (r p.1 + 1 ≤ r p.2)

theorem edge_lt {r : Point → ℕ} {edges : List (Point × Point)}
    (hr : rising r edges = true) {i j : Point} (hm : (i,j) ∈ edges) :
    r i + 1 ≤ r j := of_decide_eq_true (List.all_eq_true.mp hr (i,j) hm)

def rootLevel (i : Fin 16) := if i.val < 8 then level else opposite

theorem rootLevel_zero (i : Fin 16) : rootLevel i z = rootLevel i az := by
  unfold rootLevel
  split <;> rfl

theorem roots_rising : ∀ i : Fin 16, rising (pulled (turns i) (rootLevel i))
    (if i.val % 2 = 0 then shortEdges else longEdges) = true := by decide

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F} {r : Point → ℕ}

theorem swift_depth (hr : rising r shortEdges = true) (hτ : Twist τ) (a b : F) :
    Depth r 1 (swift hτ a b) := by
  intro x i hx
  cases i <;> simp (disch := apply edge_lt hr; decide) only
    [swift_apply,shortMap,hx,mul_zero,add_zero]

theorem long_depth (hr : rising r longEdges = true) (τ : F ≃+* F) (a : F) :
    Depth r 1 (long τ a) := by
  intro x i hx
  cases i <;> simp (disch := apply edge_lt hr; decide) only
    [long_apply,shear,hx,mul_zero,add_zero]

theorem root_depth (hτ : Twist τ) (i : Fin 16) (a b : F) :
    Depth (rootLevel i) 1 (rootElt hτ i a b) := by
  unfold rootElt
  apply Depth.spin (rootLevel_zero i)
  have he := roots_rising i
  split <;> rename_i hi
  · rw [ite_eq_left hi] at he
    exact swift_depth he hτ a b
  rw [ite_eq_right hi] at he
  exact long_depth he τ a

end GI.Wilson.Triangular
