module

public import GIReduce.Bound.Ordinary.Linked.Round

@[expose] public section

/-!
# Screening generators before sending the next round

An earlier reply can influence the next subgroup. Recheck the
length and source constraints directly on the generators. The
cost proof can then use the same controls on every trace.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n l : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) (i : Fin k) (u : ℕ) (z : GeneratorCoset (t.S.isotropy i))

def accepted (g : t.S.isotropy i) :=
  decide (u = 0) || (List.finRange k).all fun j =>
    decide (j ∉ A.ball i u) || (t.points j).all fun x =>
      decide (t.source x = t.source (t.S.points.act x g.val))

theorem accepted_iff (g : t.S.isotropy i) :
    t.accepted A i u g = true ↔ g ∈ A.stabilizer t.S i u t.source := by
  change _ ↔ u ≠ 0 → ∀ j ∈ A.ball i u, t.S.holds t.source t.source j g.val
  simp only [accepted,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_finRange,forall_const,t.mem_points]
  constructor
  · rintro (he | he) hn
    · exact (hn he).elim
    exact fun j hj => (he j).resolve_left (not_not.mpr hj)
  intro h
  by_cases hu : u = 0
  · exact Or.inl hu
  exact Or.inr fun j => or_iff_not_imp_left.mpr (fun hj => h hu j (not_not.mp hj))

def screen :=
  decide (z.generators.length ≤ t.width^3) && z.generators.all (t.accepted A i u)

theorem screen_iff : t.screen A i u z = true ↔
    z.generators.length ≤ t.width^3 ∧ t.groupAt i z ≤ A.stabilizer t.S i u t.source := by
  simp only [screen,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,t.accepted_iff,
    groupAt,listGroup,Subgroup.closure_le]
  rfl

theorem screen_of_exact {b : Fin n → Bool} (h : z.solutions = A.rooted t.S i u t.source b)
    (hs : z.generators.length ≤ t.width^3) : t.screen A i u z = true :=
  (t.screen_iff _ _ _ _).mpr ⟨hs,A.stabilizes _ _ _ _ _ h⟩

def start (i : Fin k) : GeneratorCoset (t.S.isotropy i) := ⟨t.subgroupGens i,1⟩

theorem start_exact (b : Fin n → Bool) :
    (t.start i).solutions = A.rooted t.S i 0 t.source b := by
  rw [A.rooted_zero,start,GeneratorCoset.solutions,t.subgroupGens_eq]
  exact Set.eq_univ_of_forall fun g => mem_rightSet.mpr (Subgroup.mem_top _)

theorem short_width {v : Answer (t.S.isotropy i)} (h : Tables.Compact m v)
    (hv : v = some z) : z.generators.length ≤ t.width^3 :=
  ((h _ hv).trans (Nat.pow_le_pow_left (le_of_lt t.dimensions.1) _)).trans
    (Nat.pow_le_pow_right t.positive (by decide))

end GI.Faithful.Linked.Input
