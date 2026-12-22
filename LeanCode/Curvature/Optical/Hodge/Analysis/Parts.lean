import Curvature.Optical.Hodge.Analysis.Connection

/-!
# Compact tests for the spatial gradient

Definition 76.1 (`st:hodge:setting`), parts (6) and (7). Apply
the geometric integration by parts formula to each orthonormal
direction. Differentiating the pairing cancels the corrections on
all the old tensor slots. The divergence of the direction accounts
for the added covector slot in the adjoint.
-/

open Filter MeasureTheory Module Set IsManifold Bundle
open scoped ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Setting
open Sharp (X)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) (ht : t ∈ Icc 0 s)
    {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "I" => 𝓘(ℝ,X)
local notation "V" => Components 𝕜 r
local notation "W" => Gradient 𝕜 r

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem grad_compact {u : X → V} (hu : HasCompactSupport u) :
    HasCompactSupport (H.grad ht u) := by
  apply HasCompactSupport.intro (K := tsupport u) hu
  intro x hx
  apply PiLp.ext
  intro i
  change H.conn ht u x i = 0
  rw [conn,fderiv_of_notMem_tsupport ℝ hx,zero_apply,image_eq_zero_of_notMem_tsupport hx,
    Components.action_zero,sub_zero]

theorem negTrace_compact {Z : X → W} (hZ : HasCompactSupport Z) :
    HasCompactSupport (H.negTrace ht Z) := by
  apply HasCompactSupport.intro (K := tsupport Z) hZ
  intro x hx
  have he : Z =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [negTrace, Finset.sum_eq_zero, neg_zero]
  intro i _
  have hi : (fun y => Z y i) =ᶠ[𝓝 x] (fun _ => 0) :=
    he.mono fun y hy => congrArg (fun z : W => z i) hy
  rw [conn,hi.fderiv_eq,hi.eq_of_nhds,fderiv_const_apply,zero_apply,
    Components.action_zero,sub_zero,smul_zero,add_zero]

theorem scalar_parts {u : X → 𝕜} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
    (i : Fin 2) :
    (∫ x, fderiv ℝ u x (H.e t x i) ∂H.area t) =
      -(∫ x, (H.γ_metric ht).divergence (H.axis t i) x • u x ∂H.area t) := by
  letI := H.area_finite ht
  let Y := H.axis t i
  have hY := (H.axis_smooth ht i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hc : Continuous (fun x => fderiv ℝ u x (H.e t x i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply (H.axis_regular ht i).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := H.area t)
    (HasCompactSupport.intro (K := tsupport u) hk (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]))
  have hj : Integrable (fun x => (H.γ_metric ht).divergence Y x • u x) (H.area t) :=
    (((H.γ_metric ht).divergence_continuous hY).smul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := tsupport u) hk (fun x hx => by
        rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport hx,smul_zero]))
  have he (L : 𝕜 →L[ℝ] ℝ) :
      L (∫ x, fderiv ℝ u x (H.e t x i) ∂H.area t) =
      L (-(∫ x, (H.γ_metric ht).divergence Y x • u x ∂H.area t)) := by
    have hφ := (L.contDiff.comp hu).contMDiff.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have hK : IsCompact (tsupport (L ∘ u) ∩ vectorSupport Y) :=
      (show IsCompact (tsupport (L ∘ u)) from hk.comp_left (map_zero L)).inter_right isClosed_closure
    have h := ((H.γ_metric ht).global_parts (EuclideanSpace.basisFun (Fin 2) ℝ) hY hφ hK).2.2
    rw [H.area_metric ht] at h
    rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hj]
    have hd (x : X) : mvfderiv I (L ∘ u) x (Y x) = L (fderiv ℝ u x (H.e t x i)) := by
      rw [mvfderiv,mfderiv_eq_fderiv,fderiv_comp _ L.differentiableAt
        (hu.differentiable (by simp) x),L.fderiv]
      rfl
    change (∫ x, L (u x) * (H.γ_metric ht).divergence Y x ∂H.area t) =
      -(∫ x, mvfderiv I (L ∘ u) x (Y x) ∂H.area t) at h
    simp only [hd] at h
    simp only [map_smul,smul_eq_mul,mul_comm]
    linarith only [h]
  exact RCLike.ext (he RCLike.reCLM) (he RCLike.imCLM)

theorem conn_pair {u v : X → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (i : Fin 2) (x : X) :
    fderiv ℝ (fun y => ⟪v y,u y⟫_𝕜) x (H.e t x i) =
      ⟪v x,H.conn ht u x i⟫_𝕜 + ⟪H.conn ht v x i,u x⟫_𝕜 := by
  have hs := Components.action_skew (fun j k => H.omega ht i j k x)
    (fun j k => H.omega_skew ht i j k x) (v x) (u x)
  rw [fderiv_inner_apply 𝕜 (hv.differentiable (by simp) x) (hu.differentiable (by simp) x),
    conn,conn,inner_sub_left,inner_sub_right,hs]
  abel

theorem integral_conn {u v : X → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (i : Fin 2) :
    (∫ x, ⟪v x,H.conn ht u x i⟫_𝕜 ∂H.area t) =
      -(∫ x, ⟪H.conn ht v x i + (H.γ_metric ht).divergence (H.axis t i) x • v x,u x⟫_𝕜
        ∂H.area t) := by
  letI := H.area_finite ht
  have hA := (hv.continuous.inner (H.conn_smooth ht hu i).continuous (𝕜 := 𝕜)).integrable_of_hasCompactSupport
    (μ := H.area t) (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left])
  have hB := ((H.conn_smooth ht hv i).continuous.inner hu.continuous (𝕜 := 𝕜)).integrable_of_hasCompactSupport
    (μ := H.area t) (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [conn, fderiv_of_notMem_tsupport ℝ hx,zero_apply,image_eq_zero_of_notMem_tsupport hx,
        Components.action_zero,sub_zero,inner_zero_left])
  have hC : Continuous (fun x => (H.γ_metric ht).divergence (H.axis t i) x • ⟪v x,u x⟫_𝕜) :=
    ((H.γ_metric ht).divergence_continuous ((H.axis_smooth ht i).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞))).smul (hv.continuous.inner hu.continuous (𝕜 := 𝕜))
  have hD := hC.integrable_of_hasCompactSupport (μ := H.area t)
    (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left,smul_zero])
  have h := H.scalar_parts ht (hv.inner 𝕜 hu)
    (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left]) i
  simp only [H.conn_pair ht hu hv] at h
  rw [integral_add hA hB] at h
  simp only [inner_add_left, inner_smul_left_eq_smul]
  rw [integral_add hB hD]
  exact (eq_sub_of_add_eq h).trans (by abel)

theorem parts {u : X → V} {Z : X → W} (hu : ContDiff ℝ ∞ u) (hZ : ContDiff ℝ ∞ Z)
    (hk : HasCompactSupport Z) :
    (∫ x, ⟪Z x,H.grad ht u x⟫_𝕜 ∂H.area t) =
    (∫ x, ⟪H.negTrace ht Z x,u x⟫_𝕜 ∂H.area t) := by
  letI := H.area_finite ht
  have hi (i : Fin 2) : HasCompactSupport (fun x => Z x i) :=
    HasCompactSupport.intro (K := tsupport Z) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; rfl
  have hd (i : Fin 2) := (contDiff_piLp 2).mp hZ i
  simp only [PiLp.inner_apply (x := Z _),negTrace,inner_neg_left,sum_inner,integral_neg]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => H.integral_conn ht hu (hd i) (hi i) i
  · intro i _
    have hc := (H.γ_metric ht).divergence_continuous ((H.axis_smooth ht i).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞))
    refine (((H.conn_smooth ht (hd i) i).continuous.add
      (hc.smul (hd i).continuous)).inner hu.continuous (𝕜 := 𝕜)).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro (K := tsupport (fun x => Z x i)) (hi i) fun x hx => by
      have hh := image_eq_zero_of_notMem_tsupport hx
      change ⟪H.conn ht (fun y => Z y i) x i + (H.γ_metric ht).divergence (H.axis t i) x • Z x i,u x⟫_𝕜 = 0
      rw [conn, fderiv_of_notMem_tsupport ℝ hx,zero_apply,hh,Components.action_zero,
        sub_zero,smul_zero,add_zero,inner_zero_left]
  · intro i _
    refine ((hd i).continuous.inner (H.conn_smooth ht hu i).continuous (𝕜 := 𝕜)).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro (K := tsupport Z) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; exact inner_zero_left _

end Curvature.Optical.Hodge.Setting
