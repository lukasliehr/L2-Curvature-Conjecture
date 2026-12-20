import Curvature.Extension.Classical.Products.Lift

/-!
# Four bounded bilinear operators for constraint extension

Lemma 42.5, `st:classical-extension:map`, part08.tex lines 408–551.
Each operator acts on the actual Hilbert classes and takes the indicated
pointwise value outside a Lebesgue null set.
-/

open Filter MeasureTheory Set Module

noncomputable section

namespace Curvature.Extension.Classical

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G)

def mulAA : A E →L[ℝ] A F →L[ℝ] A G := scalarAA.lift B
def mulAT : A E →L[ℝ] T F →L[ℝ] T G := scalarAT.lift B
def mulTT : T E →L[ℝ] T F →L[ℝ] Z G := scalarTT.lift B
def mulAZ : A E →L[ℝ] Z F →L[ℝ] Z G := scalarAZ.lift B

theorem mulAA_repr (u : A E) (v : A F) :
    (mulAA B u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x) :=
  scalarAA.lift_repr B u v

theorem mulAT_repr (u : A E) (v : T F) :
    (mulAT B u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x) :=
  scalarAT.lift_repr B u v

theorem mulTT_repr (u : T E) (v : T F) :
    (mulTT B u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x) :=
  scalarTT.lift_repr B u v

theorem mulAZ_repr (u : A E) (v : Z F) :
    (mulAZ B u v).repr =ᵐ[volume] fun x => B (u.repr x) (v.repr x) :=
  scalarAZ.lift_repr B u v

theorem mulAA_representative [FiniteDimensional ℝ G] (u : A E) (v : A F) :
    (mulAA B u v).representative = fun x => B (u.representative x) (v.representative x) := by
  refine A.representative_unique _
    ((B.continuous.comp u.continuous_representative).clm_apply v.continuous_representative) ?_
  filter_upwards [mulAA_repr B u v, u.representative_ae, v.representative_ae] with x he hu hv
  simp only [hu, hv, he]

end Curvature.Extension.Classical
