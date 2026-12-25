module

public import GIE.Routes.Middle

@[expose] public section

/-! # A quadratic threshold for clique subdivisions -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

/- The construction follows the connected-bag proof in Diestel, Graph Theory,
second edition, Section 8.1 (Lemmas 8.1.2 and 8.1.3). Counts here are oriented.
We use Hall matchings for the linkages and charge only edges outside single bags. -/

variable [DecidableEq V] [Fintype V] {h m k : ℕ}

theorem realize (n : m = 4*h) (v : m*m = k) (s : Cohesive G U k)
    (g : Fork G U m) (w : Thick G U k M) : Nonempty (CliqueSubdivision G h) := by
  have t := (port_card m).trans v
  obtain ⟨f,o⟩ := initial s w g.inside t
  obtain ⟨b,r,u,c⟩ := rows (clean f) n (v.le.trans (o.many w t))
  obtain ⟨l,d⟩ := middle o.toFamily w t r
  apply subdivision (b.trans g.branch) (channel f r l) _ (fun _ _ => d.apart o w.toBags c)
  · intro e
    obtain ⟨x,p⟩ := w.nonempty _ (d.mem e)
    have a := o.to_middle w.toBags (d.left e) (d.mem e) p
    have a' := o.to_middle w.toBags (d.right e) (d.mem e) p
    have t₁ := g.adjacent (r e.val)
    have t₂ := g.adjacent (r (flipPort e))
    rw [u] at t₁ t₂
    exact ⟨_,_,t₁,(a.mono (union_subset_union subset_union_left (Subset.refl _))).trans
      (a'.symm.mono (union_subset_union subset_union_right (Subset.refl _))),t₂.symm⟩
  · intro e i m
    exact g.out (b i) (union_subset
      (union_subset (o.sub w.toBags _) (o.sub w.toBags _)) (w.sub _ (d.mem e)) m)

theorem force (hh : 0 < h) (s : A.Nonempty) (e : 8192*h^2*A.card ≤ size G A) :
    Nonempty (CliqueSubdivision G h) := by
  let m := 4*h
  have p : 0 < m := by unfold m; omega
  have hk := Nat.mul_pos p p
  have eq : 512*(m*m) = 8192*h^2 := by unfold m; ring
  obtain ⟨T,_,a⟩ := obtain_minimal hk s (by rw [eq]; exact e)
  obtain ⟨U,⟨g⟩,u,v,z⟩ := a.fork p rfl
  obtain ⟨M,w⟩ := dense_bags hk u z
  exact realize rfl rfl v g w

theorem sparse (eg : ExcludesCliqueSubdivision G h) (hh : 0 < h) (A : Finset V) :
    size G A ≤ 8192*h^2*A.card := by
  rcases A.eq_empty_or_nonempty with rfl|w
  · simp [size,mass]
  · exact le_of_not_gt fun e => eg (force hh w e.le)

end GIE.Routes
