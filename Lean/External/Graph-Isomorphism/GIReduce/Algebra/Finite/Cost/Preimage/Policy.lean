module

public import GIReduce.Algebra.Finite.Cost.Preimage.Kernels
public import GIReduce.Algebra.Finite.Cost.Preimage.Visits
public import GIReduce.Algebra.Finite.Cost.Preimage.Fees

@[expose] public section

/-!
# Paying for the preimages on selector stages and at every terminal
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Fibers

open ScalarProgram
open scoped IsMulCommutative

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)

def stageLimit (d b : ℕ) := chainUnits d b (d*d) (d*d)

def center (a d : List N.G) (hl : d.length ≤ Nat.card P * Nat.card P)
    (hd : ⁅listGroup d,listGroup d⁆ ≤ listGroup a)
    (hc : listGroup a ≤ N.central (listGroup d)) [IsMulCommutative (N.algebra (listGroup a))] :
    Fee (stageLimit (Fintype.card P) c.b) := by
  let _ := (N.algebraData a).decEq
  have := N.finite_algebra (listGroup a)
  have he := measured_spec (N.restrict d) (N.characters a d hd hc) e.points
  have ht := he.2
  erw [N.characters_length a d hd hc] at ht
  refine ⟨_,ht.trans ?_⟩
  have eq : (N.restrict d).gens.length = d.length := by simp [Frame.restrict,Transport.asMembers]
  rw [eq]
  rw [Nat.card_eq_fintype_card] at hl
  unfold stageLimit chainUnits
  gcongr

def field (hn : 0 < N.dimension) (X : N.Stage) [IsDomain (N.algebra X.A)] :
    Fee (stageLimit (Fintype.card P) c.b) := by
  have := N.algebra_commutes X.commutes
  have hA : X.A.Normal := X.normalA
  have hE : X.E.Normal := X.normalE
  have hC : X.C.Normal := N.central_normal X.E
  let z := N.centralList X.e
  have he : listGroup z = X.C := N.centralList_eq _ (X.central_bound hn)
  by_cases ht : N.contains X.a z
  · exact free _
  · have : (listGroup z).Normal := he.symm ▸ hC
    have h : X.A < listGroup z := lt_of_le_not_ge (X.layer.central.trans he.ge)
      (fun h => ht ((N.contains_iff _ _).mpr h))
    have hd := N.layerRows_spec_of_le X.a z h X.residual
    have hc := hd.2.2.1.trans he.le
    exact center e X.a (N.layerRows X.a z) (N.compact_length _) hd.2.2.2
      (X.layer.le.trans (Solvable.commuteWith_flip hc))

def stage (hn : 0 < N.dimension) (X : N.Stage) : Fee (stageLimit (Fintype.card P) c.b) :=
  have := X.normalA
  N.inspectWith hn X.a X.commutes (fun _ => free _) (fun _ => field e hn X)

def rates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := stageRate P * stageLimit (Fintype.card P) c.b
  body := limit p (Fintype.card P) c.b c.g
  start _ := free _
  main e hn := stagesFee hn (stage e hn)
  simple _ _ := free _
  narrow _ _ _ := free _
  affine e x hs := affine e x hs
  subspace e x _ hs := subspace e x hs
  cut _ _ _ _ _ _ := free _
  gather _ _ _ _ _ _ := free _

end GI.FiniteAlgebra.Dispatch.Cost.Fibers
