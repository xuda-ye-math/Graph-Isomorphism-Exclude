module

public import GIReduce.Table.Fixed.Direct
public import GIReduce.Table.Fixed.Merge.Dispatch

@[expose] public section

/-!
# The single nonabelian job at the first factor

The lifted first factor acts transitively. The alignment is the identity,
and the job retains the original table restricted to the residual block.
-/

namespace GI.RAM.First.Direct

open Tables GI.Faithful

variable {d s : ℕ} {G : Type} [Group G] {R : Numbered d s G} {t : Tables.Input G}
    (x : Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬IsMulCommutative F.U)

def job : Fixed.Job s x.acting :=
  Fixed.Job.ofFactor ((Fixed.task x).first F) (mt ((Fixed.task x).first_abelian F).mp ha)
    x.action (Fixed.task x).low_eq.le (Fixed.Direct.origin x F) 1 x.restricted

end GI.RAM.First.Direct
