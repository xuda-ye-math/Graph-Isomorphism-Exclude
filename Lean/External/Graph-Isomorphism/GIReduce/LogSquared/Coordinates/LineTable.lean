module

public import GIReduce.LogSquared.Coordinates.Section

@[expose] public section

/-!
# Separating quotient maps with pairwise distinct kernels
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

structure LineTable (E V : Type) [Field E] [AddCommGroup V] [Module E V] where
  vectors : List V
  forms : List (Dual E V)
  source : Spans E vectors
  target : Spans E forms
  nonzero : ∀ f ∈ forms, f ≠ 0
  distinct : (forms.map (fun f => E ∙ f)).Nodup

namespace LineTable

variable (A : LineTable E V)

abbrev Index := Fin A.forms.length
def read (i : A.Index) := A.forms.get i

theorem ne (i : A.Index) : A.read i ≠ 0 := A.nonzero _ (List.get_mem _ _)

theorem joint : Function.Injective (fun x i => A.read i x) := by
  intro x y he
  by_contra hn
  obtain ⟨f,hf,hv⟩ := separates A.target (sub_ne_zero.mpr hn)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hf
  exact hv ((map_sub _ x y).trans (sub_eq_zero.mpr (congrFun he i)))

variable [DecidableEq E]

def lift (i : A.Index) (c : E) := c • pivot A.vectors (A.read i)

theorem right_inverse (i : A.Index) (c : E) : A.read i (A.lift i c) = c :=
  section_eq A.source (A.ne i) c

noncomputable def pieces : Pieces E V where
  I := A.Index
  W _ := E
  q := A.read
  onto i c := ⟨A.lift i c,A.right_inverse i c⟩
  joint := A.joint

theorem unique {i j : A.Index} (h : ∀ x, A.read i x = 0 → A.read j x = 0) : i = j := by
  have he := same_line A.source (A.ne i) (A.ne j) h
  have hd := List.Nodup.of_map _ A.distinct
  exact hd.get_inj_iff.mp ((List.nodup_map_iff_inj_on hd).mp A.distinct _
    (List.get_mem _ i) _ (List.get_mem _ j) he)

theorem kernels : Function.Injective (fun i => LinearMap.ker (A.read i)) := by
  intro i j he
  change LinearMap.ker (A.read i) = LinearMap.ker (A.read j) at he
  apply A.unique
  intro x hx
  exact LinearMap.mem_ker.mp (he ▸ (LinearMap.mem_ker.mpr hx : x ∈ LinearMap.ker (A.read i)))

end LineTable

end GI.LogSquared.Coordinates

