import Curvature.Optical.Hodge.Codazzi
import Curvature.Geometry.OpticalBasic.LocalMetric

/-!
# Differentiating the squared shear on a fixed section

For `st:hodge:trace-gradient`, realize the transported shear as a
smooth covariant tensor on the parameter plane. Metric compatibility
then differentiates its squared norm with no derivatives of the
frame or of the inverse metric left over.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis Basis₂ SlabField)
open SectionCurl.Commutator (tensor slice_smooth)
open Chart (Form)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {t : ℝ}

local notation "C" => ClosedData.cylinder 0 s X
local notation "R" => 𝓘(ℝ,X)
local notation "J₀" => Time.Domain.closedInterval G.d.lt

def shear (z : ℝ × X) : Form X := G.P.second z - ((1/2:ℝ) * G.τ z) • G.γ z

theorem shear_smooth : ContDiffOn ℝ ∞ G.shear C :=
  G.second_smooth.sub ((contDiffOn_const.mul G.τ_smooth).smul G.γ_smooth)

theorem h_tensor : G.h = tensor G.shear := by
  funext y
  apply SectionCurl.Commutator.tensor_eq (F := G.h) (z := y)
  intro v w
  rw [G.h_apply,χ,G.P.χ_apply]
  rfl

theorem h_sq (hz : z ∈ C) : G.length G.h z ^ 2 = G.pair G.h G.h z := by
  obtain ⟨e,he⟩ := G.ortho hz
  apply Real.sq_sqrt
  change 0 ≤ G.pair G.h G.h z
  rw [G.pair_eq hz he]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem h_regular (ht : t ∈ Icc 0 s) :
    Tensor.RegularOn basis ∞ (fun y : X => G.h (t,y)) univ := by
  let F : BilinearField R X := fun y => G.shear (t,y)
  have he : (fun y : X => G.h (t,y)) = Tensor.ofFormField F := by
    rw [G.h_tensor]
    rfl
  have hs : ContDiff ℝ ∞ (fun y => G.shear (t,y)) :=
    slice_smooth (J := J₀) G.shear_smooth ht
  rw [he,Tensor.regularOn_ofFormField_iff,Atlas.smoothEntries_iff_preferred]
  intro y
  have hc : Atlas.coefficients (chartAt X y) F = fun x => G.shear (t,x) :=
    Temporal.Interior.coefficients_refl _
  rw [hc]
  exact hs.contDiffAt

theorem pairComponents (hz : z ∈ C) (F H : SlabField 0 2) :
    G.pair F H z =
      ∑ i : Fin 2 → Fin 2, ∑ j : Fin 2 → Fin 2,
        bilinear (F z) (basis (i 0)) (basis (i 1)) *
        bilinear (H z) (basis (j 0)) (basis (j 1)) *
          ∏ a, G.P.G z (i a) (j a) := by
  have hi : Matrix.of (fun i j => G.flat z (basis i) (basis j)) = G.gram z := by
    ext i j
    rw [Matrix.of_apply,G.gram_apply,G.flat_apply hz]
  rw [pair,Tensor.metricPair_components basis _ (G.flat_symm hz)]
  simp only [Fintype.sum_prod_type,Fintype.sum_subsingleton _ Fin.elim0,
    Finset.univ_eq_empty (α := Fin 0),Finset.prod_empty,one_mul,hi]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h (A : Tensor X 0 2) (w : Fin 2 → Fin 2) :
      Tensor.components basis 0 2 A (Fin.elim0,w) =
        bilinear A (basis (w 0)) (basis (w 1)) := by
    rw [Tensor.components_eq_evaluate,Subsingleton.elim (basis.dualBasis ∘ Fin.elim0) Fin.elim0]
    exact value_two A (basis ∘ w)
  rw [h,h]
  rfl

theorem h_continuous : ContinuousOn (G.pair G.h G.h) C := by
  apply ContinuousOn.congr _ (fun _ hz => G.pairComponents hz G.h G.h)
  have he (i : Fin 2 → Fin 2) :
      ContinuousOn (fun z => bilinear (G.h z) (basis (i 0)) (basis (i 1))) C := by
    simp only [G.h_tensor,SectionCurl.Commutator.tensor_apply]
    exact (G.shear_smooth.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((he i).mul (he j)).mul (continuousOn_finsetProd _ fun _ _ => G.inverse_continuous _ _)

end Curvature.Optical.Hodge.Geometry
