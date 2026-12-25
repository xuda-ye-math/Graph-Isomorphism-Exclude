module

public import GITheory.LogSquared.Models.Retag
public import GITheory.LogSquared.Models.Decode

@[expose] public section

/-!
# The linear search on the decoded presentation and the original generators
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical GI.LogSquared.Classical.Natural
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open _root_.CFSG.Open GI.Simple.ClassicalBridge
variable {E K X : Type} [Field E] [Field K] [Algebra E K]
    [AddCommGroup X] [Module E X] [FiniteDimensional E X]
    {J : Subgroup (MulAut T)} {Q : ProjectiveRight E J X}

variable {n p : ℕ} [Fact p.Prime] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] [DecidableEq E]

def nameEquiv {H : Type} [Group H] (e : H ≃* T) (J : Subgroup (MulAut T)) :
    renamed e J ≃* J where
  toFun := forgetName e J
  invFun j := ⟨(MulAut.congr e).symm j.val,by
    change MulAut.congr e ((MulAut.congr e).symm j.val) ∈ J
    rw [MulEquiv.apply_symm_apply]
    exact j.property⟩
  left_inv j := Subtype.ext ((MulAut.congr e).symm_apply_apply j.val)
  right_inv j := Subtype.ext ((MulAut.congr e).apply_symm_apply j.val)
  map_mul' := map_mul _

def renameGenerators {H : Type} [Group H] (e : H ≃* T) (s : List J) :
    List (renamed e J) := s.map (nameEquiv e J).symm.toMonoidHom

theorem renameGenerators_top {H : Type} [Group H] (e : H ≃* T) {s : List J}
    (hs : listGroup s = ⊤) : listGroup (renameGenerators e s) = ⊤ := by
  rw [renameGenerators,listGroup_map,hs,
    Subgroup.map_top_of_surjective _ (nameEquiv e J).symm.surjective]

theorem sl_readout (hn : 3 ≤ n) (hp : (p : K) ≠ 0)
    (e : PSL(n+2,F) ≃* T) (hJ : GI.Simple.inner T ≤ J)
    (hi : Absolute K Q (innerAction hJ)) (hd : 2 ≤ finrank E X)
    (hs : Splits (dualAction (Q.comap (forgetName e J))) (innerMap (rename_inner e hJ)))
    (w : CoverTable SL(n+2,F))
    {l : Dual (ZMod p) F} (hl : l 1 = 1) (i : Unit ⊕ Ix n ≃ Fin (n+2))
    {v : List X} (hv : Spans E v) {forms : List (Dual E X)} (hf : Spans E forms)
    {s : List J} (hg : listGroup s = ⊤) :
    ∃ t, (covectors (by omega) hs w.all l i hv forms (renameGenerators e s)
        (finrank E X)).map (fun z => dualProducts z.2) = some t ∧ FourthLines Q t := by
  have hi' : InnerIrreducible (Q.comap (forgetName e J)) (innerMap (rename_inner e hJ)) :=
    (inner_pull (absolute_rename e hJ hi) (LinearRoot.proj_surj (ι := Fin (n+2)) (F := F))).inner
  obtain ⟨x,t,he,_,ht,_⟩ := covectors_spec (by omega) (prime_ne (E := E) p hp) hd hi'
    hs w.all hl i hv hf (renameGenerators_top e hg)
  refine ⟨dualProducts t,by rw [he]; rfl,original_lines e ?_⟩
  exact from_dual _ (by omega) (a := 42) (by omega) (listed_full ht)

end GI.LogSquared.Models

