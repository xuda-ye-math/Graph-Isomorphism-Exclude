module

public import GIReduce.Bound.Height.AlignedTables.Panel

@[expose] public section

/-!
# Independence of the paired table

An isolated witness on one side pairs with the identity on the
other. Equal kernels on a single side stay equal after pullback.
-/

namespace GI.Faithful.Linked.Panel

variable {G H Q : Type} [Group G] [Group H] [Group Q] {k n : ℕ}
    {D : Window Q k n} (P : Panel D G) (R : Panel D H)

abbrev system := (P.twin R).sides

theorem left_row (i : Fin k) (g : P.Pairs R) :
    g ∈ (P.system R).rowKernel (Twin.tag 0 i) ↔
      P.common R g = 1 ∧ P.Silent i (P.left R g) := by
  rw [P.silent_iff]
  constructor
  · intro h
    exact ⟨h.1,fun p hp ha => ((P.twin R).side_row _ _ _ h.1).mp h p ⟨hp,ha⟩⟩
  exact fun h => ((P.twin R).side_row _ _ _ h.1).mpr (fun p hp => h.2 p hp.1 hp.2)

theorem right_row (i : Fin k) (g : P.Pairs R) :
    g ∈ (P.system R).rowKernel (Twin.tag 1 i) ↔
      P.common R g = 1 ∧ R.Silent i (P.right R g) := by
  rw [R.silent_iff]
  constructor
  · intro h
    exact ⟨h.1,fun p hp ha => ((P.twin R).side_row _ _ _ h.1).mp h p ⟨hp,ha⟩⟩
  exact fun h => ((P.twin R).side_row _ _ _ h.1).mpr (fun p hp => h.2 p hp.1 hp.2)

theorem left_equal (i j : Fin k) (h : P.Same i j) :
    (P.system R).rowKernel (Twin.tag 0 i) = (P.system R).rowKernel (Twin.tag 0 j) := by
  ext g
  rw [P.left_row,P.left_row]
  exact and_congr_right (fun hg => h _ hg)

theorem right_equal (i j : Fin k) (h : R.Same i j) :
    (P.system R).rowKernel (Twin.tag 1 i) = (P.system R).rowKernel (Twin.tag 1 j) := by
  ext g
  rw [P.right_row,P.right_row]
  exact and_congr_right (fun hg => h _ ((P.common_eq R g).symm.trans hg))

theorem independent (hp : P.Complete) (hr : R.Complete) : (P.system R).FullClasses := by
  apply ((P.system R).full_iff).mpr
  intro j g hg
  obtain ⟨⟨r,i⟩,rfl⟩ := finProdFinEquiv.surjective j
  have hd : r = 0 ∨ r = 1 := by omega
  change P.common R g = 1 at hg
  rcases hd with rfl | rfl
  · obtain ⟨a,ha,hi,hj⟩ := hp i (P.left R g) hg
    let y : P.Pairs R := ⟨(a,1),ha.trans R.top.map_one.symm⟩
    have hy : P.common R y = 1 := ha
    refine ⟨y,hy,?_,?_⟩
    · apply (P.left_row R i _).mpr
      rw [map_mul,map_inv,hg,hy,inv_one,mul_one,map_mul,map_inv]
      exact ⟨rfl,hi⟩
    intro u
    obtain ⟨⟨r,t⟩,rfl⟩ := finProdFinEquiv.surjective u
    intro hn
    have hd : r = 0 ∨ r = 1 := by omega
    rcases hd with rfl|rfl
    · exact (P.left_row R t y).mpr ⟨hy,hj t (fun e => hn (P.left_equal R _ _ e))⟩
    exact (P.right_row R t y).mpr ⟨hy,R.silent_one _⟩
  obtain ⟨a,ha,hi,hj⟩ := hr i (P.right R g) ((P.common_eq R g).symm.trans hg)
  let y : P.Pairs R := ⟨(1,a),P.top.map_one.trans ha.symm⟩
  have hy : P.common R y = 1 := P.top.map_one
  refine ⟨y,hy,?_,?_⟩
  · apply (P.right_row R i _).mpr
    rw [map_mul,map_inv,hg,hy,inv_one,mul_one,map_mul,map_inv]
    exact ⟨rfl,hi⟩
  intro u
  obtain ⟨⟨r,t⟩,rfl⟩ := finProdFinEquiv.surjective u
  intro hn
  have hd : r = 0 ∨ r = 1 := by omega
  rcases hd with rfl|rfl
  · exact (P.left_row R t y).mpr ⟨hy,P.silent_one _⟩
  exact (P.right_row R t y).mpr ⟨hy,hj t (fun e => hn (P.right_equal R _ _ e))⟩

end GI.Faithful.Linked.Panel
