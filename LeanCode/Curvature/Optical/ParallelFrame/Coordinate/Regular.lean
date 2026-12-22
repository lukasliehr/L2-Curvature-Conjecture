import Curvature.Optical.ParallelFrame.Coordinate.Form
import Curvature.Optical.ParallelFrame.Covariant.Transport

/-!
# Smooth coefficients of the null form in the parallel frame

For `st:fd096-1:frame-coordinate` the time derivative of each
moving coefficient is precisely the corresponding coefficient of
the time covariant derivative. Use this also at both time caps.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (SlabField)
open SectionCurl.Commutator (read raised tensor D_time D_smooth D_apply D_bilinear Z T Γ
  Dt_tensor timeTwo)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X
local notation "∂₀" => SectionCurl.Commutator.D

def pairField (F : SlabField 0 2) (i j : Fin 2) (z : ℝ × X) :=
  bilinear (F z) (H.frame z.1 z.2 i) (H.frame z.1 z.2 j)

theorem χ_pair_smooth (i j : Fin 2) : ContDiffOn ℝ ∞ (H.pairField H.χ i j) D := by
  refine ((H.second_smooth.clm_apply (H.frame_smooth i)).clm_apply
    (H.frame_smooth j)).congr ?_
  exact fun z _ => H.transport.χ_apply z _ _

theorem χ_pair_rate (hz : z ∈ D) (i j : Fin 2) :
    ∂₀ J T (H.pairField H.χ i j) z = H.pairField (H.Dt H.χ) i j z := by
  let V (i : Fin 2) (y : ℝ × X) := H.frame y.1 y.2 i
  have he : H.pairField H.χ i j =
      fun y => H.transport.second y (V i y) (V j y) :=
    funext fun y => H.transport.χ_apply y _ _
  have hh := Dt_tensor (z := z) (γ := H.γ) («J» := J) H.second_smooth hz (V i z) (V j z)
  rw [SectionCurl.Dt,H.transport.A_eq hz,timeTwo,H.transport.A_eq hz] at hh
  refine Eq.trans ?_ hh.symm
  rw [he,D_bilinear T hz H.second_smooth (H.frame_smooth i) (H.frame_smooth j)]
  simp only [V,H.D_frame hz,map_neg,neg_apply]
  abel

theorem χ_pair_derivative {t : ℝ} (ht : t ∈ Icc 0 s) (x : X) (i j : Fin 2) :
    HasDerivWithinAt (fun r => H.pairField H.χ i j (r,x))
      (H.pairField (H.Dt H.χ) i j (t,x)) (Icc 0 s) t := by
  rw [← H.χ_pair_rate (ClosedData.mem ht)]
  exact D_time (z := (t,x)) («J» := J) (H.χ_pair_smooth i j) (ClosedData.mem ht)

theorem twolen_continuous (F : SlabField 0 2)
    (hc : ∀ i j, ContinuousOn (H.pairField F i j) D) :
    ContinuousOn (H.length F) D := by
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    continuousOn_finsetSum Finset.univ fun j _ => (hc i j).pow 2).sqrt.congr ?_
  intro z hz
  exact (Real.sqrt_sq (H.length_nonneg _ _)).symm.trans (congrArg Real.sqrt
    (ParallelFrame.length_sq (H.evolution.orthogonal hz.1 z.2) (F z)))

theorem χ_continuous : ContinuousOn (H.length H.χ) D :=
  H.twolen_continuous H.χ fun i j => (H.χ_pair_smooth i j).continuousOn

theorem Dt_χ_continuous : ContinuousOn (H.length (H.Dt H.χ)) D := by
  refine H.twolen_continuous _ fun i j => ?_
  exact (D_smooth («J» := J) T (H.χ_pair_smooth i j)).continuousOn.congr
    fun _ hz => (H.χ_pair_rate hz i j).symm

theorem gradient_χ_eval (z : ℝ × X) (I : Tensor.Index (Fin 2) 0 3) :
    Tensor.components (H.frame z.1 z.2) 0 3 (H.gradient H.χ z) I =
      value (H.gradient H.χ z)
        ![H.frame z.1 z.2 (I.2 0),H.frame z.1 z.2 (I.2 1),H.frame z.1 z.2 (I.2 2)] := by
  obtain ⟨i,j⟩ := I
  rw [Tensor.components_eq_evaluate, Subsingleton.elim ((H.frame z.1 z.2).dualBasis ∘ i) Fin.elim0]
  exact congrArg (value _) (by funext k; fin_cases k <;> rfl)

theorem gradient_χ_frame (I : Tensor.Index (Fin 2) 0 3) :
    ContinuousOn (fun z => Tensor.components (H.frame z.1 z.2) 0 3 (H.gradient H.χ z) I) D := by
  let v (k : Fin 3) (z : ℝ × X) := H.frame z.1 z.2 (I.2 k)
  have he (k) : ContinuousOn (v k) D := (H.frame_smooth _).continuousOn
  have hc := H.transport.commutator_metric.Γ_smooth.continuousOn
  have hd := (SectionCurl.Commutator.smooth_spatial («J» := J) H.second_smooth).continuousOn
  have hs := H.second_smooth.continuousOn
  refine ((((hd.clm_apply (he 0)).clm_apply (he 1)).clm_apply (he 2)).sub
    (((hs.clm_apply ((hc.clm_apply (he 0)).clm_apply (he 1))).clm_apply (he 2)).add
      ((hs.clm_apply (he 1)).clm_apply ((hc.clm_apply (he 0)).clm_apply (he 2))))).congr ?_
  intro z hz
  dsimp only
  rw [H.gradient_χ_eval z,H.χ_gradient hz,SectionCurl.Commutator.D_space
    («J» := J) H.second_smooth hz]
  rfl

theorem gradient_χ_continuous : ContinuousOn (H.length (H.gradient H.χ)) D := by
  refine (continuousOn_finsetSum Finset.univ fun i _ =>
    (H.gradient_χ_frame i).mul (H.gradient_χ_frame i)).sqrt.congr ?_
  intro z hz
  have ho (i j) : (H.P z.1).riemannian.flat z.2 (H.frame z.1 z.2 i) (H.frame z.1 z.2 j) =
      if i = j then 1 else 0 := H.evolution.ortho _ hz.1 _ i j
  exact congrArg Real.sqrt (Tensor.metricPair_ortho ho (H.gradient H.χ z) (H.gradient H.χ z))

end Curvature.Optical.BroadFace
