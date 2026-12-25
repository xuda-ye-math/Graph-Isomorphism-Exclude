module

public import GIReduce.Table.Fixed.SoclePrice

@[expose] public section

/-!
# Enlarging an internal presentation by redundant identities

The current table, the group, both actions, and every coset are kept
unchanged. Prefixing identities to the ambient generator list only
increases encoded lengths. We use this for one internal traversal with
large abelian factors, and remove the redundant prefix from every
outgoing question.
-/

namespace GI.Tables.Fixed.Power

open GI.Faithful GI.Bound

variable {G : Type} [Group G] {s d : ℕ} (R : Numbered d s G)

def extend (k : ℕ) : Numbered d s G where
  action := R.action
  injective := R.injective
  gens := List.replicate k 1 ++ R.gens
  generated := by rw [listGroup_append,R.generated,sup_of_le_right le_top]
  classBound := R.classBound

theorem length (k : ℕ) : (extend R k).gens.length = k + R.gens.length := by
  rw [extend,List.length_append,List.length_replicate]

theorem question_mono (k : ℕ) (q : Question d G) :
    q.measure R ≤ q.measure (extend R k) := by
  have eq : q.problem.rows (addAuxiliary (extend R k) q.extra) =
      q.problem.rows (addAuxiliary R q.extra) := rfl
  simp only [Question.measure,WreathRequest.measure,WreathRequest.packet,eq]
  simp only [GI.Faithful.Packet.encode,
    GI.Faithful.Packet.bodyCodec,GI.Faithful.Packet.groupsCodec,Codec.pair,Codec.list,
    addAuxiliary,productGenerators,extend,List.map_append,List.append_assoc,
    List.flatMap_append,List.length_append,Codec.nat_length]
  omega

variable (t : Tables.Input G) (e : ℕ)

def presentation := extend R (t.measure R ^ (e + 1))

theorem enlarged : t.measure R ^ (e + 1) ≤ t.measure (presentation R t e) := by
  apply le_trans _ (t.gens_le _)
  rw [presentation,length]
  exact Nat.le_add_right _ _

theorem original : t.measure R ≤ t.measure (presentation R t e) :=
  le_trans (Nat.le_self_pow (Nat.succ_ne_zero e) _) (enlarged R t e)

def polynomial (e : ℕ) : Monomial := ⟨0,(e + 2) * 14⟩

theorem size : t.measure (presentation R t e) ≤ (polynomial e).eval (Scales.mk d).P (t.measure R) := by
  let N := t.measure R
  have h₀ : 16 ≤ N := t.min_measure R
  have h₁ : N ≤ N ^ (e+2) := Nat.le_self_pow (by omega) _
  have ht := t.header R
  rw [polynomial,Monomial.eval,Nat.pow_zero,Nat.one_mul,Nat.pow_mul]
  apply Size.packet _ (h₀.trans h₁)
  · exact le_trans (by unfold N; omega : s + 1 ≤ N) h₁
  · exact le_trans (by unfold N; omega : t.rows + 1 ≤ N) h₁
  · rw [Input.packet,List.length_map,presentation,length]
    have hg := (t.gens_le R).trans (Nat.le_self_pow (Nat.succ_ne_zero e) _)
    exact Size.add (by omega : 2 ≤ N) le_rfl hg
  intro i j b hb
  change (t.cell i j).map (GeneratorCoset.project R.action) = some b at hb
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hb
  change (z.generators.map R.action).length ≤ (N ^ (e+2)) ^ 3
  rw [List.length_map]
  exact (t.cell_length R _ _ _ hz).trans (h₁.trans (Nat.le_self_pow (by decide) _))

end GI.Tables.Fixed.Power
