import Curvature.LowReference.TimeWindow.BulkTerms
import Curvature.LowReference.TimeWindow.FixedCaps

/-!
# Pointwise and slice bounds from the regularity fields

For `st:low-reference:time-window:bootstrap`. The spatial field of a framed window bounds the length
of the spatial connection at every point of the slab, and the component norm of the curvature in
`H¹(Σ_t)` at every time, caps included. The frame derivatives cost the factor `√Λ` from
`g ≥ Λ⁻¹` and the bound of the density. These are the two inputs of the cap estimates for the flux
and the scalar quantity.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal NNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.TimeWindow

open Bel (ChartPoint)
open Coulomb.TimeRecord (SpatialRecord)
open Harmonic (X)
open Optical.Lapse (Framed slab)
open Strategy (Slab)

universe u

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

variable {S : Slab.{u}} {Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero}

/-- The labels reach every point of the slab. -/
theorem labels_surjective (Ψ : X ≃ₘ^∞⟮S₃,S₃⟯ S.Leaf S.zero) (p : S.M) :
    ∃ z ∈ slab S.τ, S.coords Ψ z = p := by
  obtain ⟨⟨r,y⟩,rfl⟩ := S.home.surjective p
  refine ⟨((r:ℝ),Ψ.symm y),⟨r.property,mem_univ _⟩,?_⟩
  exact congrArg (fun y => S.X (r,y)) (Ψ.apply_symm_apply y)

/-- The slice norms of the frame derivatives of an array are bounded by the norms of its Cartesian
differential. -/
theorem gradient_slice {ι : Type*} [Fintype ι] {U : ι → S.M → ℝ} {W : ι → ChartPoint → ℝ} {Λ : ℝ}
    (h : InLabels Ψ U W) (hU : ∀ a, SmoothScalar A₄ (U a))
    (hW : ∀ a, ContDiffOn ℝ ∞ (W a) (slab S.τ)) (hΛ : 1 ≤ Λ)
    (hc : ∀ z ∈ slab S.τ, ∀ v : X, Λ⁻¹ * ‖v‖ ^ 2 ≤ (S.framed Ψ).g z v v ∧
      (S.framed Ψ).g z v v ≤ Λ * ‖v‖ ^ 2) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u ∈ Icc 0 S.τ, S.slice 2 (S.len (S.grad U)) u ≤
      K * eLpNorm (fun x : X => spaceGradient (arrayField W) (u,x)) 2 volume := by
  have hΛ₀ : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨K,hK,hn⟩ := density_constant (E := Sobolev.Gradient 3 (EuclideanSpace ℝ ι))
    (Real.rpow_pos_of_pos hΛ₀ _) (density_mem S Ψ hΛ fun x =>
      hc (0,x) ⟨left_mem_Icc.mpr S.positive.le,mem_univ x⟩) 2
  refine ⟨ENNReal.ofReal √Λ * K,ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK,fun u hu => ?_⟩
  rw [(h.grad hU).slice 2 hu,mul_assoc]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := √Λ)
    (g := fun x : X => spaceGradient (arrayField W) (u,x)) (.of_forall fun x => ?_) 2).trans
      (mul_le_mul_right (hn _) _)
  have hz : ((u,x) : ChartPoint) ∈ slab S.τ := ⟨hu,mem_univ x⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt hΛ₀.le]
  exact frame_gradient_le (S.framed Ψ) hz hΛ₀ (fun v => (hc _ hz v).1) hW

variable (h : SpatialRecord (S.framed Ψ))
include h

/-- The spatial connection is bounded on the slab. -/
theorem connection_finite : S.sup (S.len S.A) < ⊤ := by
  obtain ⟨C,hC⟩ := h.connection_bounded
  refine (iSup_le fun p => ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  obtain ⟨z,hz,rfl⟩ := labels_surjective Ψ p
  rw [spatial_labels.length hz,← ofReal_norm,norm_norm]
  exact ENNReal.ofReal_le_ofReal (hC z hz)

/-- The component norm of the curvature in `H¹(Σ_t)` is bounded on the closed time interval. -/
theorem curvature_finite : curvatureSup S 0 S.τ < ⊤ := by
  obtain ⟨Λ,hΛ,hc⟩ := h.comparison
  obtain ⟨-,K₀,hK₀⟩ := (curvature_labels (Ψ := Ψ)).path hΛ
    (fun x v => hc (0,x) ⟨left_mem_Icc.mpr S.positive.le,mem_univ _⟩ v) one_le_two h.curvature
  obtain ⟨K,hK,hn⟩ := gradient_slice (curvature_labels (Ψ := Ψ)) (R_smooth S)
    (S.framed Ψ).R_smooth hΛ hc
  obtain ⟨C,hC⟩ := h.curvature_sobolev
  have hf : (K₀:ℝ≥0∞) ^ 2 + (K * (C:ℝ≥0∞) ^ (1/2 : ℝ)) ^ 2 < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top ENNReal.coe_lt_top,ENNReal.pow_lt_top
      (ENNReal.mul_lt_top hK.lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        ENNReal.coe_ne_top))⟩
  refine (iSup₂_le fun t _ => ?_).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (y := (1/2 : ℝ)) (by norm_num) hf.ne)
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [curvatureSq_eq]
  refine add_le_add (pow_le_pow_left' (hK₀ t t.property) 2) (pow_le_pow_left' ?_ 2)
  refine (hn t t.property).trans (mul_le_mul_right (root_le.mpr ?_) _)
  exact le_add_self.trans (hC t t.property)

end Curvature.LowReference.TimeWindow
