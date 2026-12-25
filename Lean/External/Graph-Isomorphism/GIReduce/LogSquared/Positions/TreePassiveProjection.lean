module

public import GIReduce.LogSquared.Positions.TreePassiveDispatch

@[expose] public section

/-!
# Construct the corrected kernel using the full passive projection
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Subgroup Batch
variable {S I Q : Type} [Group S] [Group Q] {T : I → Type} [∀ i, Group (T i)]
    (A : Named S I) (π : S →* Q) (f : ∀ i, S →* T i)

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
variable (h : Labels A π f) (B : Finset I)

include h in
theorem joint : Discrepancy.Joint f π := by
  intro x y hs hp
  apply mul_inv_eq_one.mp
  exact h.detect _ (by rw [map_mul,map_inv,hp,mul_inv_cancel])
    (fun i => by rw [map_mul,map_inv,hs,mul_inv_cancel])

theorem outside_eq : (Discrepancy.outside f π B).ker = supported π f B := by
  ext g
  rw [supported_iff,MonoidHom.mem_ker]
  exact ⟨fun he => ⟨congrArg Prod.snd he,fun i hi => congrArg (fun p => p.1 ⟨i,hi⟩) he⟩,
    fun ⟨hp,ho⟩ => Prod.ext (funext fun i => ho i i.property) hp⟩

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C)

abbrev corrected := Discrepancy.batchKernel R.action B (joint A π f h)

theorem commutes : R.Commutes (corrected A π f h B R) (supported π f B) := by
  rw [← outside_eq]
  intro g hg d hd v
  exact ((Discrepancy.batch_iff R.action B (joint A π f h) d).mp hd).2 g hg v |>.symm

end Passive

end Mixed
end GI.LogSquared.Positions
end

