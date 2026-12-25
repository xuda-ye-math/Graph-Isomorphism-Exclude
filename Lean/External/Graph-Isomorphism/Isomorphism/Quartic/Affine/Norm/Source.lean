module

public import GIMachine.Quartic.Affine.Norm.Result
public import GIMachine.Quartic.Affine.Nonunit.Table

@[expose] public section

/-!
# A norm instance on one RAM tape

The tape contains the characteristic, three dimensions, the multiplication
table of the top field and the coordinates of the embedded target unit.
All dimensions are unary. The algorithm receives no arithmetic oracle,
inverse table or list of field elements.
-/

noncomputable section

namespace GI.RAM.Quartic.Norm

open Module GI.FiniteAlgebra Formula First.Labels Nonunit

structure Source where
  p : ℕ
  e : ℕ
  [prime : Fact p.Prime]
  K : Type
  L : Type
  [base : Field K]
  [top : Field L]
  [finiteK : Finite K]
  [finiteL : Finite L]
  [decideL : DecidableEq L]
  [over : Algebra K L]
  [scalarK : Algebra (ZMod p) K]
  [scalarL : Algebra (ZMod p) L]
  b : Basis (Fin e) (ZMod p) L
  v : Kˣ

attribute [instance] Source.prime Source.base Source.top Source.finiteK Source.finiteL
  Source.decideL Source.over Source.scalarK Source.scalarL

namespace Source

variable (s : Source)

def i := finrank (ZMod s.p) s.K
def m := finrank s.K s.L

theorem dimensions : s.i * s.m = s.e := by
  let _ : IsScalarTower (ZMod s.p) s.K s.L := IsScalarTower.of_algebraMap_eq fun z =>
    DFunLike.congr_fun (RingHom.ext_zmod (algebraMap (ZMod s.p) s.L)
      ((algebraMap s.K s.L).comp (algebraMap (ZMod s.p) s.K))) z
  rw [i,m,finrank_mul_finrank (ZMod s.p) s.K s.L,finrank_eq_card_basis s.b,Fintype.card_fin]

def input := Codec.nat.put s.p ++ (Codec.nat.put s.e ++ (Codec.nat.put s.i ++
  (Codec.nat.put s.m ++ pair (Affine.Radical.table s.b)
    (unitWord s.b (includeUnits s.K s.L s.v)))))

def answer := normPreimage s.p s.b s.m (s.p ^ s.i - 1) (s.p ^ s.e - 1) s.v

def output := unitWord s.b s.answer

theorem correct : Algebra.norm s.K (s.answer : s.L) = (s.v : s.K) :=
  normPreimage_degrees s.b s.v

theorem transform (roots : BinomialRoots) : Transform input output := by
  intro α Γ f h
  unfold input at h
  obtain ⟨hp,h⟩ := readNat h
  obtain ⟨he,h⟩ := readNat h
  obtain ⟨hi,h⟩ := readNat h
  obtain ⟨hm,h⟩ := readNat h
  obtain ⟨ht,hv⟩ := readPair h
  have visible := of_table (fun a => (f a).b) hp he ht
  exact normPreimage_of_roots roots visible (fun a => (f a).v) hv hm hi

end Source
end GI.RAM.Quartic.Norm
