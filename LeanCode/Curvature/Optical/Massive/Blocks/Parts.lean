import Curvature.Optical.Massive.Blocks.Plane
import Curvature.Optical.Massive.Blocks.Skew

/-!
# Compact integration for the differentiated block

For `st:fd110-1:blocks` and `st:fd110-1:rows`, integrate one frame
direction at a time. The divergence of that direction is precisely
the connection correction on the added covector slot.
-/

open Filter MeasureTheory Module Set Manifold IsManifold Bundle
open scoped ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Massive

open Sharp (X)
open Sobolev (Gradient)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

namespace Plane

variable (P : Plane)

local notation "I" => 𝓘(ℝ,X)

theorem scalar_parts {u : X → ℂ} (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u)
    (i : Fin 2) :
    (∫ x, fderiv ℝ u x (P.e x i) ∂P.area) =
      -(∫ x, (P.metric).divergence (P.field i) x • u x ∂P.area) := by
  let Y := P.field i
  have hY := (P.field_smooth i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hc : Continuous (fun x => fderiv ℝ u x (P.e x i)) :=
    (hu.continuous_fderiv (by simp)).clm_apply (P.regular i).continuous
  have hi := hc.integrable_of_hasCompactSupport (μ := P.area)
    (HasCompactSupport.intro (K := tsupport u) hk (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]))
  have hj : Integrable (fun x => (P.metric).divergence Y x • u x) (P.area) :=
    (((P.metric).divergence_continuous hY).smul hu.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (K := tsupport u) hk (fun x hx => by
        rw [Pi.smul_apply',image_eq_zero_of_notMem_tsupport hx,smul_zero]))
  have he (L : ℂ →L[ℝ] ℝ) :
      L (∫ x, fderiv ℝ u x (P.e x i) ∂P.area) =
      L (-(∫ x, (P.metric).divergence Y x • u x ∂P.area)) := by
    have hφ := (L.contDiff.comp hu).contMDiff.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have hK : IsCompact (tsupport (L ∘ u) ∩ vectorSupport Y) :=
      (show IsCompact (tsupport (L ∘ u)) from hk.comp_left (map_zero L)).inter_right isClosed_closure
    have h := ((P.metric).global_parts (EuclideanSpace.basisFun (Fin 2) ℝ) hY hφ hK).2.2
    rw [P.area_metric] at h
    rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hj]
    have hd (x : X) : mvfderiv I (L ∘ u) x (Y x) = L (fderiv ℝ u x (P.e x i)) := by
      rw [mvfderiv,mfderiv_eq_fderiv,fderiv_comp _ L.differentiableAt
        (hu.differentiable (by simp) x),L.fderiv]
      rfl
    change (∫ x, L (u x) * (P.metric).divergence Y x ∂P.area) =
      -(∫ x, mvfderiv I (L ∘ u) x (Y x) ∂P.area) at h
    simp only [hd] at h
    simp only [map_smul,smul_eq_mul,mul_comm]
    linarith only [h]
  exact RCLike.ext (he RCLike.reCLM) (he RCLike.imCLM)

end Plane

namespace Block

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] {D : Block W} (h : D.Metric) (P : Plane)

theorem grad_entry {u : X → W} (hu : ContDiff ℝ ∞ u) (i : Fin 2) :
    ContDiff ℝ ∞ (fun x => D.grad P u x i) :=
  (contDiff_piLp 2).mp (D.grad_smooth P hu) i

omit [IsScalarTower ℝ ℂ W] in
theorem grad_entry_zero {u : X → W} {x : X} (hx : x ∉ tsupport u) (i : Fin 2) :
    D.grad P u x i = 0 := by
  rw [grad_apply,fderiv_of_notMem_tsupport ℝ hx,zero_apply,image_eq_zero_of_notMem_tsupport hx,
    map_zero,smul_zero,zero_add]

def negTrace (D : Block W) (P : Plane) (Z : X → Gradient 2 W) (x : X) : W :=
  -∑ i, (D.grad P (fun y => Z y i) x i + P.metric.divergence (P.field i) x • Z x i)

theorem negTrace_smooth {Z : X → Gradient 2 W} (hZ : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (D.negTrace P Z) := by
  have hd (i) := (contDiff_piLp 2).mp hZ i
  have hv (i) : ContDiff ℝ ∞ (fun x => P.metric.divergence (P.field i) x) := by
    simp only [P.field_divergence]
    exact ContDiff.sum fun j _ => P.omega_smooth j j i
  exact (ContDiff.sum fun i _ =>
    (grad_entry (D := D) P (hd i) i).add ((hv i).smul (hd i))).neg

omit [IsScalarTower ℝ ℂ W] in
theorem negTrace_compact {Z : X → Gradient 2 W} (hZ : HasCompactSupport Z) :
    HasCompactSupport (D.negTrace P Z) := by
  apply HasCompactSupport.intro (K := tsupport Z) hZ
  intro x hx
  have he : Z =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [negTrace, Finset.sum_eq_zero, neg_zero]
  intro i _
  have hi : (fun y => Z y i) =ᶠ[𝓝 x] (fun _ => 0) :=
    he.mono fun y hy => congrArg (fun z : Gradient 2 W => z i) hy
  rw [grad_apply,hi.fderiv_eq,hi.eq_of_nhds,fderiv_const_apply,zero_apply,
    map_zero,smul_zero,smul_zero,zero_add,zero_add]

include h in
theorem grad_pair {u v : X → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (i : Fin 2) (x : X) :
    fderiv ℝ (fun y => ⟪v y,u y⟫_ℂ) x (P.e x i) =
      ⟪v x,D.grad P u x i⟫_ℂ + ⟪D.grad P v x i,u x⟫_ℂ := by
  rw [fderiv_inner_apply ℂ (hv.differentiable (by simp) x) (hu.differentiable (by simp) x),
    grad_apply,grad_apply,inner_add_left,inner_add_right,inner_smul_left_eq_smul,
    inner_smul_right_eq_smul,h _ _,smul_neg]
  abel

include h in
theorem integral_grad {u v : X → W} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hk : HasCompactSupport v) (i : Fin 2) :
    (∫ x, ⟪v x,D.grad P u x i⟫_ℂ ∂P.area) =
      -(∫ x, ⟪D.grad P v x i + P.metric.divergence (P.field i) x • v x,u x⟫_ℂ ∂P.area) := by
  have hA := (hv.continuous.inner (grad_entry (D := D) P hu i).continuous (𝕜 := ℂ)).integrable_of_hasCompactSupport
    (μ := P.area) (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left])
  have hB := ((grad_entry (D := D) P hv i).continuous.inner hu.continuous (𝕜 := ℂ)).integrable_of_hasCompactSupport
    (μ := P.area) (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [grad_entry_zero P hx,inner_zero_left])
  have hC : Continuous (fun x => P.metric.divergence (P.field i) x • ⟪v x,u x⟫_ℂ) :=
    (P.metric.divergence_continuous ((P.field_smooth i).of_le
    (by simp : (1:ℕ∞ω) ≤ ∞))).smul (hv.continuous.inner hu.continuous (𝕜 := ℂ))
  have hD := hC.integrable_of_hasCompactSupport (μ := P.area)
    (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left,smul_zero])
  have he := P.scalar_parts (hv.inner ℂ hu)
    (HasCompactSupport.intro (K := tsupport v) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,inner_zero_left]) i
  simp only [grad_pair h P hu hv] at he
  rw [integral_add hA hB] at he
  simp only [inner_add_left, inner_smul_left_eq_smul]
  rw [integral_add hB hD]
  exact (eq_sub_of_add_eq he).trans (by abel)

include h in
theorem parts {u : X → W} {Z : X → Gradient 2 W} (hu : ContDiff ℝ ∞ u) (hZ : ContDiff ℝ ∞ Z)
    (hk : HasCompactSupport Z) :
    (∫ x, ⟪Z x,D.grad P u x⟫_ℂ ∂P.area) =
    (∫ x, ⟪D.negTrace P Z x,u x⟫_ℂ ∂P.area) := by
  have hi (i : Fin 2) : HasCompactSupport (fun x => Z x i) :=
    HasCompactSupport.intro (K := tsupport Z) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; rfl
  have hd (i : Fin 2) := (contDiff_piLp 2).mp hZ i
  simp only [PiLp.inner_apply (x := Z _),negTrace,inner_neg_left,sum_inner,integral_neg]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => integral_grad h P hu (hd i) (hi i) i
  · intro i _
    have hc := P.metric.divergence_continuous ((P.field_smooth i).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞))
    refine (((grad_entry (D := D) P (hd i) i).continuous.add
      (hc.smul (hd i).continuous)).inner hu.continuous (𝕜 := ℂ)).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro (K := tsupport (fun x => Z x i)) (hi i) fun x hx => by
      have hh := image_eq_zero_of_notMem_tsupport hx
      change ⟪D.grad P (fun y => Z y i) x i + P.metric.divergence (P.field i) x • Z x i,u x⟫_ℂ = 0
      rw [grad_entry_zero P hx,hh,smul_zero,add_zero,inner_zero_left]
  · intro i _
    refine ((hd i).continuous.inner (grad_entry (D := D) P hu i).continuous (𝕜 := ℂ)).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.intro (K := tsupport Z) hk fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; exact inner_zero_left _

end Block
end Curvature.Optical.Massive
