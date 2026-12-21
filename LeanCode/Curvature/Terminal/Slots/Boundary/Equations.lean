import Curvature.Terminal.Slots.Boundary.Local
import Curvature.DivCurl.Components.Derivative

/-!
# Gauss, Codazzi and the electric component at the cap

The mean-curvature term is retained. The position of the normal in
the last curvature slot of the Codazzi equation fixes the sign of
the term with one normal. Only pointwise Ricci vanishing enters the
electric component.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Terminal.Slots
open Harmonic (X)
open DivCurl
open DivCurl.MaximalVacuum (position normalCoord patch normalD position_apply
  normalCoord_apply mem_patch correction)
open Chart Atlas Hypersurface
open Tensor.WeightedContractions

local notation "I" => 𝓘(ℝ,X)
variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace X M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]

namespace Plaque

variable {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    (h : Plaque g j T) {p q : M}

local notation "b₀" => Initial.basis
local notation "χ" => chartAt X p
local notation "hχ" => chart_mem_maximalAtlas («I» := I) (n := ∞) p

variable (b : Frame h.spatial p) {s : Slice X (X × ℝ)}

private theorem derivative_local (hx : χ p ∈ s.U)
    (hm : s.h = coefficients χ (inducedField I J j g))
    (hb : s.b =ᶠ[𝓝 (χ p)] coefficients χ h.k) (i a l : Spatial) :
    Inputs.derivative (data h.spatial (h.k_smooth b₀).coarea b) i a l =
      s.db (χ p) (Tensor.modelDirection X p (b.val i)) (Tensor.modelDirection X p (b.val a))
        (Tensor.modelDirection X p (b.val l)) := by
  letI := tangent_finite I p
  let D := Tensor.covariantDerivative b₀ h.spatial.toSmoothMetric (Tensor.ofFormField h.k) p
  have hi := Tensor.insert_basis b.val D i Fin.elim0 ![a,l]
  have he : (Fin.cons i ![a,l] : Fin 3 → Spatial) = ![i,a,l] := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hi
  rw [data_derivative,← hi]
  unfold D
  rw [Tensor.covariantDerivative_insert,Local.covAt_ofFormField b₀ h.spatial.toSmoothMetric hx hm hb,
    Tensor.components_eq_evaluate,Tensor.ofBilinear_apply]
  rfl

theorem equations (hv : ∀ u v, h.ambient.ricciValue (j p) u v = 0) :
    Equations (data h.spatial (h.k_smooth b₀).coarea b)
      (Slots.ambient h.spatial b h.ambient.toSmoothMetric (T p) (mfderiv I J j p).toLinearMap) := by
  obtain ⟨s,hx,hε,hm,hb,hR,hvac⟩ := h.local_slice b hv
  let e := b.val.map (Tensor.modelDirection X p).toLinearEquiv
  let D := data h.spatial (h.k_smooth b₀).coarea b
  have hp := mem_chart_source X p
  have hD (i) : (differential hχ hp).symm (e i) = b.val i :=
    (differential hχ hp).symm_apply_apply _
  have he (i l) : s.h (χ p) (e i) (e l) = if i = l then 1 else 0 := by
    rw [hm,coefficients_apply hχ hp,hD,hD]
    exact b.property i l
  have hk (i l) : Inputs.second D i l = s.b (χ p) (e i) (e l) := by
    rw [hb.eq_of_nhds,coefficients_apply hχ hp,hD,hD]
    exact data_second _ _ _ _ _
  have hd (i a l) : Inputs.derivative D i a l = s.db (χ p) (e i) (e a) (e l) :=
    h.derivative_local b hx hm hb i a l
  have hi : Local.intrinsic s (χ p) e = DivCurl.curvature h.spatial b := by
    funext i l a c
    rw [Local.intrinsic,hm,DivCurl.curvature,h.spatial.toSmoothMetric.four_inChart hχ hp]
    rfl
  have hr : Inputs.ric D = Local.ricciBlock s (χ p) e := by
    unfold D
    rw [data_ric,(DivCurl.traces h.spatial b).1,← hi]
    ext i l
    exact (s.tangent_ricci_sum hx e he (e i) (e l)).symm
  have hmean : (Inputs.second D).trace = s.mean (χ p) := by
    rw [s.mean_eq_sum hx e he]
    exact Finset.sum_congr rfl fun _ _ => hk _ _
  change Local.ambient s (χ p) e = _ at hR
  rw [← hR]
  change Equations D (Local.ambient s (χ p) e)
  have hsym := Local.pair_symmetry s (χ p) e hx
  refine ⟨data_metric _ _ _,hsym,?_,?_,?_⟩
  · intro i l a c
    have H : spatialModel (Inputs.ric D) = Local.intrinsic s (χ p) e :=
      (data_curvature _ _ _).symm.trans hi.symm
    rw [H,hk,hk,hk,hk]
    simp only [Local.ambient,Local.frame_succ,Local.intrinsic]
    rw [s.gauss hx,hε]
    ring
  · intro i l a
    rw [hd,hd]
    simp only [Local.ambient,Local.frame_succ,Local.frame_zero]
    rw [s.codazzi hx,hε]
    ring
  · intro i l
    have hprod : (∑ a, Inputs.second D i a * Inputs.second D a l) =
        s.b (χ p) (e i) (s.shape (χ p) (e l)) := by
      rw [s.b_shape_sum hx e he]
      exact Finset.sum_congr rfl fun a _ => by rw [hk,hk,s.b_symm hx (e a),mul_comm]
    have H := s.signed_ricci hx (e i) (e l)
    rw [hε,hvac] at H
    rw [hsym.first,hsym.second,neg_neg,hprod,hmean,hk,hr]
    simp only [Local.ambient,Local.frame_succ,Local.frame_zero,
      Local.ricciBlock,Matrix.of_apply]
    unfold Slice.electric at H
    linarith only [H]

end Plaque
end Curvature.Terminal.Slots
