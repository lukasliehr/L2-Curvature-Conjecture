import Curvature.Optical.ParallelFrame.Coordinate.Majorant

/-!
# Pointwise variation of the Christoffel symbols

In `st:fd096-1:frame-coordinate` the Christoffel derivative is
controlled using its lower-index variation. All three lower
indices are evaluated on unit Cartesian vectors before using
the plane comparison to recover the vector output.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.BroadFace

open Sharp (X)
open Sharp.Frame (SlabField)
open Tensor (oneFormEquiv)
open Sobolev (axis)
open SectionCurl.Commutator (Γ B nablaK)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s η h K₀ Λ : ℝ} (H : BroadFace s η h K₀ Λ E M) {z : ℝ × X}

local notation "J" => Time.Domain.closedInterval H.d.lt
local notation "D" => ClosedData.cylinder 0 s X

theorem sqrt_bound {r : ℝ} (hr : 1 ≤ r) : √r ≤ r :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hr,by nlinarith⟩

theorem dual_axis (hz : z ∈ D) (i j : Fin 2) :
    |(H.frame z.1 z.2).repr (axis i) j| ≤ Λ := by
  rw [← (H.frame_orthogonal hz).coord]
  exact (H.coeff_le hz i j).trans (sqrt_bound H.one_le)

theorem frame_value_le (hz : z ∈ D) {r : ℕ} (F : SlabField 0 r) (I : Fin r → Fin 2) :
    |value (F z) (fun k => H.frame z.1 z.2 (I k))| ≤ H.length F z := by
  let e := H.frame z.1 z.2
  have he (i j) : (H.P z.1).riemannian.flat z.2 (e i) (e j) =
      if i = j then 1 else 0 := H.evolution.ortho _ hz.1 _ i j
  have hh := Tensor.metricNorm_ortho he (F z)
  refine le_trans ?_ hh.ge
  have hv : Tensor.components e 0 r (F z) (Fin.elim0,I) = value (F z) (fun k => e (I k)) := by
    rw [Tensor.components_eq_evaluate, Subsingleton.elim (e.dualBasis ∘ Fin.elim0) Fin.elim0]
    rfl
  change |value (F z) (fun k => e (I k))| ≤ _
  rw [← hv,← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 (Tensor.components e 0 r (F z)) :
    EuclideanSpace ℝ (Tensor.Index (Fin 2) 0 r)) (Fin.elim0,I)

theorem axis_value_le (hz : z ∈ D) {r : ℕ} (F : SlabField 0 r) (I : Fin r → Fin 2) :
    |value (F z) (fun k => axis (I k))| ≤ 2^r * Λ^r * H.length F z := by
  let e := H.frame z.1 z.2
  rw [value,← Tensor.covariant_apply,Observer.expand _ e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ => H.length F z * Λ^r) fun J' _ => ?_).trans_eq ?_)
  · rw [abs_mul,Finset.abs_prod]
    refine mul_le_mul ?_ ?_ (by positivity) (H.length_nonneg _ _)
    · rw [Tensor.covariant_apply _ Fin.elim0]
      exact H.frame_value_le hz F J'
    · simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (Finset.prod_le_prod (s := Finset.univ)
          (fun k _ => abs_nonneg (e.repr (axis (I k)) (J' k))) (fun k _ => H.dual_axis hz _ _))
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring

theorem gradient_χ_axis (hz : z ∈ D) (i j k : Fin 2) :
    |value (H.gradient H.χ z) ![axis i,axis j,axis k]| ≤ 8*Λ^3 * H.length (H.gradient H.χ) z := by
  have he : (fun a => axis (![i,j,k] a)) = ![axis i,axis j,axis k] := by
    funext a
    fin_cases a <;> rfl
  rw [← he,show (8:ℝ) = 2^(3:ℕ) by norm_num]
  exact H.axis_value_le hz (H.gradient H.χ) ![i,j,k]

theorem dP_axis (hz : z ∈ D) (i : Fin 2) :
    |oneFormEquiv X (Chart.dP H.n z) (axis i)| ≤ H.length (Chart.dP H.n) z * Λ := by
  refine (H.one_le_length hz (Chart.dP H.n) _).trans
    (mul_le_mul_of_nonneg_left ?_ (H.length_nonneg _ _))
  exact (Real.sqrt_le_sqrt (by simpa using (H.comparison z hz (axis i)).2)).trans
    (sqrt_bound H.one_le)

theorem weighted_axis (hz : z ∈ D) (i j k : Fin 2) :
    |nablaK J H.γ z (axis i) (axis j) (axis k)| ≤ 8*Λ^3 * H.weight z := by
  have hn := H.transport.n_pos (H.on_face hz)
  have hΛ := H.one_le
  have hh := H.evolution.orthogonal hz.1 z.2
  rw [H.K_spatial hz]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hn]
  refine (add_le_add (mul_le_mul (H.lapse _ hz).2 (H.gradient_χ_axis hz i j k)
    (abs_nonneg _) (zero_le_one.trans hΛ))
    (mul_le_mul (H.dP_axis hz i) (ParallelFrame.section_entry hh (H.χ z) j k)
      (abs_nonneg _) (mul_nonneg (H.length_nonneg _ _) (zero_le_one.trans hΛ)))).trans ?_
  change Λ * _ + _ * (Λ * H.length H.χ z) ≤ _
  have hx : Λ^2 ≤ 8*Λ^3 :=
    (pow_le_pow_right₀ hΛ (by decide : 2 ≤ 3)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hy := mul_le_mul_of_nonneg_right hx (mul_nonneg (H.length_nonneg (Chart.dP H.n) z)
    (H.length_nonneg H.χ z))
  unfold weight
  linarith only [hy,mul_nonneg (pow_nonneg (zero_le_one.trans hΛ) 3)
    (H.length_nonneg (H.Dt H.χ) z)]

theorem variation_bound (hz : z ∈ D) (i j : Fin 2) :
    ‖B J H.γ z (axis i) (axis j)‖ ≤ 48*Λ^4 * H.weight z := by
  have hΛ := H.one_le
  have hw := H.weight_nonneg z
  refine (ParallelFrame.norm_le_pair (H.P z.1)
    (by positivity : 0 ≤ 24*Λ^3 * H.weight z) (x := z.2) ?_).trans_eq (by ring)
  intro k
  rw [H.P_g hz.1,H.transport.commutator_metric.variation hz]
  exact (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (H.weighted_axis hz i j k) (H.weighted_axis hz j i k)))
    (H.weighted_axis hz k i j)).trans_eq (by ring))

end Curvature.Optical.BroadFace
