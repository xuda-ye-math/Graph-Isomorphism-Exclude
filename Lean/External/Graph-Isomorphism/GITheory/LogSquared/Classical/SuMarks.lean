module

public import GITheory.LogSquared.Classical.SuParameters

@[expose] public section

/-!
# Fixed vectors and the unitary stabilizer in the original module
-/

namespace GI.LogSquared.Classical.Twist.Data.Unitary
open CFSG.Open GI.Height.OuterBudget.Unitary Multiplicative
open scoped MatrixGroups
noncomputable section

variable {F : Type} [Field F] [StarRing F] {n q : ℕ}

variable {m : ℕ} (d : Model F q)

abbrev Slice (ι : StatedSU n q F →* StatedSU m q F) (i : Col n F →+ Col m F) :=
  Inclusion (pairing n d.k) (pairing m d.k) action action ι i

variable {d} {ι : StatedSU n q F →* StatedSU m q F} {i : Col n F →+ Col m F}

theorem pull (e : Slice d ι i) (g : StatedSU n q F) (v : Col n F) (h : ι g • i v = i v) :
    act g v = v := by
  have he : i (act g v) = i v := (e.action g v).symm.trans h
  by_contra hne
  obtain ⟨w,hw⟩ := detect d.trace d.z _ (sub_ne_zero.mpr hne)
  rw [← e.pair,← e.pair,map_sub i,he,sub_self] at hw
  simp only [map_zero,AddMonoidHom.zero_apply,sub_zero] at hw
  have hz := congrArg (fun t : Multiplicative (traceZero F) => t.toAdd.val) hw
  exact d.moved (sub_eq_zero.mp (Eq.symm hz)).symm

theorem small_flag {p : ℕ} (e : Slice d ι i) (h : 16 ≤ n) (k : n ≤ 19) :
    Ladder.{0} (Col m F) p q 2 ι n := by
  refine .small h k (fun j => i (Pi.single j 1)) ?_
  intro g hg
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  change act g _ = act 1 _
  rw [act_one]
  exact pull e g _ (hg j)

variable [Finite F] {φ : StatedSU (n+2) q F →* StatedSU m q F}
    {j : Col (n+2) F →+ Col m F}

theorem marks (e : Slice d φ j) :
    ∃ v : Fin 2 → Col m F, ∀ g, (∀ t, φ g • v t = v t) → ∃ l, embed d l = g := by
  let v : Fin 2 → V (Fin n) F := ![(0,0,1),(1,0,0)]
  refine ⟨fun t => j (chart d n (v t)),fun g hg => ?_⟩
  obtain ⟨u,rfl⟩ := onto d g
  have h (t : Fin 2) : u.val (v t) = v t := by
    have he := pull e (lift d u) _ (hg t)
    rw [lift_apply] at he
    exact (chart d n).injective he
  obtain ⟨l,hl⟩ := stabilizer d (h 0) (h 1)
  exact ⟨l,congrArg (lift d) hl⟩

omit [Finite F] in
theorem pair_inv (d : Model F q) (g : StatedSU n q F) (x y : Col n F) :
    pairing n d.k (action g x) (action g y) = pairing n d.k x y := by
  apply Subtype.ext
  change d.k * B (act g y) (act g x) - star d.k * B (act g x) (act g y) = _
  rw [invariant d,invariant d]
  rfl

end
end GI.LogSquared.Classical.Twist.Data.Unitary
