module

public import GITheory.Abelian.Types.Rows

@[expose] public section

/-!
# Top matching and simultaneous restoration for arbitrary rows

Projecting the entries independently characterizes successful top
values. The three-entry law lifts to a coset of synchronized elements.
-/

namespace GI.Abelian.Types.Projection.Rows

variable {G Q I : Type*} [Group G] [Group Q] {H : Subgroup G}
    {p : Projection H Q} (S : p.Rows I)

def projected : Table Q I := fun i j => p.π '' S.table i j

def solutions := {z : S.group | ∀ i, S.atRow z i ∈ S.table i (S.action.act i (S.outer z))}

theorem projected_compatible : Compatible S.action S.projected where
  moves := by
    rintro i j _ ⟨g,hg,rfl⟩
    exact S.compatible.moves hg
  ternary := by
    rintro i i' j j' _ _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩ ⟨l,hl,rfl⟩
    exact ⟨_,S.compatible.ternary hg hk hl,by rw [map_mul,map_mul,map_inv]⟩

theorem preimage : S.together ⁻¹' S.solutions = Matches (S.action.comap p.π) S.table := rfl

theorem image : S.outer '' S.solutions = Matches S.action S.projected := by
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    exact ⟨_,hz i,S.atRow_top z i⟩
  · intro h
    choose f hf ht using (show ∀ i, ∃ g, g ∈ S.table i (S.action.act i q) ∧ p.π g = q from h)
    exact ⟨S.pack q f ht,hf,rfl⟩

theorem ternary : TernaryClosed S.solutions := by
  intro x y z hx hy hz i
  let j := S.action.act (S.action.act i (S.outer x)) (S.outer y)⁻¹
  have hy' : S.atRow y j ∈ S.table j (S.action.act i (S.outer x)) := by
    simpa only [j,RightAction.inv_act] using hy j
  rw [S.atRow_mul,S.atRow_mul,S.atRow_inv,map_mul,map_mul,map_inv,
    RightAction.act_mul,RightAction.act_mul]
  exact S.compatible.ternary (hx i) hy' (hz j)

def source {w : S.group} (hw : w ∈ S.solutions) := translatedSubgroup S.ternary hw

theorem source_coset {w : S.group} (hw : w ∈ S.solutions) :
    RightSet (S.source hw) w = S.solutions :=
  rightSet_translatedSubgroup S.ternary hw

theorem source_iff {w : S.group} (hw : w ∈ S.solutions) (f : I → H) :
    S.separately f ∈ S.source hw ↔
      ∀ i, (f i).val * S.atRow w i ∈ S.table i (S.action.act i (S.outer w)) := by
  change S.separately f * w ∈ S.solutions ↔ _
  apply forall_congr'
  intro i
  rw [S.atRow_mul,map_mul,show S.outer (S.separately f) = 1 from rfl,one_mul,
    RightAction.act_one]
  rfl

end GI.Abelian.Types.Projection.Rows
