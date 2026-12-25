module

public import GIMachine.Quartic.Affine.Principal.Inspection

@[expose] public section

/-!
# Four outcomes of a principal layer search

Two bits distinguish a terminal scalar kernel, a strict restriction,
an abelian section and a perfect section. Only the perfect section
needs to retain the atom selected in the search.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

variable {p d m : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d} (u : M.G →* Perm m)

def gens (K : M.NormalNode) := (Codec.permutation m).list.put (K.gens.map u)

def layerCode {K : M.NormalNode} : M.LayerDecision K → Bits
  | .scalar _ => [false,false]
  | .restrict r => false :: true :: record u r.toRestriction
  | .abelian L => true :: false :: (Driver.frame (gens u L.lower) ++ gens u L.upper)
  | .perfect L => true :: true :: (Driver.frame (gens u L.w.lower) ++
      (Driver.frame (gens u L.w.upper) ++ (Codec.permutation m).put (u L.w.seed)))

end GI.RAM.First.Quartic.Inflation.Affine.Principal
