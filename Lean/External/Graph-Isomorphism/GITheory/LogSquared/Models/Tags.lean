module

public import GITheory.LogSquared.Models.MatrixTables

@[expose] public section

/-!
# Finite family tags for one field and one parameter triple
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

inductive Tag (F : Type) (m : ℕ) where
  | sl
  | sp
  | su
  | quad (A : Matrix (Fin m) (Fin m) F)

variable [DecidableEq F] {b : Parameter}

def tags (s : CoverTable F) (b : Parameter) : List (Tag F b.m) :=
  .sl :: ((if b.m = 2*(b.m/2) then [.sp] else []) ++
    (if b.a = (b.a/2)*2 then [.su] else []) ++ (formCandidates s.rows b.m).map Tag.quad)

def Eligible (b : Parameter) : Tag F b.m → Prop
  | .sl => True
  | .sp => b.m = 2*(b.m/2)
  | .su => b.a = (b.a/2)*2
  | .quad A => (quadratic A).polarBilin.Nondegenerate

theorem mem_tags (s : CoverTable F) (t : Tag F b.m) :
    t ∈ tags s b ↔ Eligible b t := by
  cases t with
  | sl => simp [tags,Eligible]
  | sp => simp [tags,Eligible,List.mem_ite_nil_right]
  | su => simp [tags,Eligible,List.mem_ite_nil_right]
  | quad A =>
    have hm : A ∈ formCandidates s.rows b.m ↔ (quadratic A).polarBilin.Nondegenerate := by
      rw [formCandidates,List.mem_filter,polarTest_iff s.all]
      exact and_iff_right (arrays_all s.all _ _)
    simp [tags,Eligible,List.mem_ite_nil_right,hm]

theorem tags_count [Finite F] {t : ℕ} (h : Fits t b) (s : CoverTable F)
    (hf : Nat.card F = b.p^b.a) : (tags s b).length ≤ 3+t^64 := by
  have hl : (formCandidates s.rows b.m).length ≤ t^64 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [arrays_size,s.length,hf]
    exact h.2.2.2
  rw [tags,List.length_cons,List.length_append,List.length_append,List.length_map]
  split <;> split <;> simp only [List.length_cons,List.length_nil] <;> omega

end GI.LogSquared.Models

