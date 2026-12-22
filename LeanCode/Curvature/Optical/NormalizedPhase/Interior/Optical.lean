import Curvature.Geometry.Optical
import Curvature.Optical.NormalizedPhase.Interior.Foliation
import Curvature.Optical.NormalizedPhase.Local

/-!
# The optical function of a normalized phase

For Lemma `st:fd119-1:slab`. On the interior the function `-U(·,ω)` has gradient `-b⁻¹L` and
`T(-U) = b⁻¹ > 0`, so it is an optical function in the sense of `st:geometry:optical-def`.
Its fields b, N, L, the screen, γ, χ and d are those of the normalized phase, and the
restriction of its form κ to the screen is κ. The screen tensors of the optical function are
projected spacetime tensors, which the identities below evaluate on arbitrary vectors.
-/

open Filter Module Set Manifold IsManifold Bundle TopologicalSpace
open scoped Curvature.NormalFoliation ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.NormalizedPhase.Phase

open Angular (Space Sphere)
open NormalData (Event Family)
open ClosedData (times includeInterior)
open NormalFoliation (box box_atlas)
open BoundaryOptics (identity_atlas in_box)
open Product (interior_diff interior_gradient interior_cov interior_second data_T)

local notation "A" => 𝓘(ℝ,Event)
local notation "ι" => ClosedData.includeInterior

variable {τ m : ℝ} {I : Set ℝ} {P : Product τ m I} {U : Family} (h : Phase P U) (θ : Sphere)

private theorem normal_part {b : ℝ} (hb : b ≠ 0) (T V : Event) :
    (-b) • ((-b⁻¹) • (T + V) + b⁻¹ • T) = V := by
  rw [smul_add,smul_smul,smul_smul,neg_mul_neg,mul_inv_cancel₀ hb,neg_mul,mul_inv_cancel₀ hb,
    one_smul,neg_one_smul]
  abel

/-- The function `-U(·,ω)` on the slab. -/
def minus (U : Family) (θ : Sphere) (q : Event) : ℝ := -U (q.1,q.2,θ)

include h in
theorem minus_smooth : ContDiffOn ℝ ∞ (minus U θ) P.slab := (h.smooth_on θ).neg

theorem minus_diff {p : Event} (hp : p ∈ P.slab) (X : Event) :
    fderivWithin ℝ (minus U θ) P.slab p X = -P.dU U p θ X := by
  unfold minus
  rw [fderivWithin_fun_neg (P.unique _ hp),neg_apply]
  rfl

section Pointwise

variable (p : times 0 τ × Space)
include h

theorem minus_at : DifferentiableWithinAt ℝ (minus U θ) P.slab (ι p) :=
  (h.minus_smooth θ).differentiableOn (by simp) _ (P.interior_mem p)

theorem optical_gradient : gradient A P.data.metric (minus U θ ∘ ι) p =
    (-(P.b U (ι p) θ)⁻¹ • P.L U (ι p) θ : Event) := by
  refine interior_gradient (h.minus_at θ p) fun X => ?_
  have hb := (h.b_pos (P.interior_mem p) θ).ne'
  rw [minus_diff θ (P.interior_mem p),map_smul,smul_apply,h.L_pair (P.interior_mem p),
    smul_eq_mul,neg_mul,inv_mul_cancel_left₀ hb]

theorem optical_time : act P.data.T (minus U θ ∘ ι) p = (P.b U (ι p) θ)⁻¹ := by
  have hd := interior_diff (h.minus_at θ p) Filter.EventuallyEq.rfl (P.T (ι p))
  rw [minus_diff θ (P.interior_mem p),← h.TU_eq (P.interior_mem p),h.TU_b (P.interior_mem p),
    neg_neg] at hd
  rw [act,data_T]
  exact hd

end Pointwise

/-- The function `-U(·,ω)` is an optical function on `(0,τ) × ℝ³`. -/
def optical : Optical.Phase P.data univ where
  dimension := by rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]; norm_num
  isOpen := isOpen_univ
  u := minus U θ ∘ ι
  smooth := by
    refine contMDiffOn_univ.mpr fun p => ?_
    have hu := (h.minus_smooth θ).contDiffAt (P.around p)
    exact hu.contMDiffAt.comp p
      (contMDiffAt_of_mem_maximalAtlas (box_atlas p.1 identity_atlas) (in_box p))
  null p _ := by
    rw [h.optical_gradient,Product.data_metric,map_smul,map_smul,smul_apply,
      h.L_null (P.interior_mem p),smul_zero,smul_zero]
  regular p _ hz := by
    have ht := h.optical_time θ p
    rw [act,hz,zero_apply] at ht
    exact (inv_pos.mpr (h.b_pos (P.interior_mem p) θ)).ne ht
  positive p _ := (inv_pos.mpr (h.b_pos (P.interior_mem p) θ)).trans_eq (h.optical_time θ p).symm

variable (p : times 0 τ × Space)

theorem optical_u (t : times 0 τ) (x : Space) : (h.optical θ).u (t,x) = -U (t.val,x,θ) := rfl

theorem optical_b : (h.optical θ).b p = P.b U (ι p) θ := by
  rw [Optical.Phase.b]
  exact (congrArg Inv.inv (h.optical_time θ p)).trans (inv_inv _)

theorem optical_N : (h.optical θ).N p = ((0,P.V U (ι p) θ) : Event) := by
  have hb := (h.b_pos (P.interior_mem p) θ).ne'
  change (-(h.optical θ).b p) • ((gradient A P.data.metric (minus U θ ∘ ι) p : Event) +
    act P.data.T (minus U θ ∘ ι) p • (P.data.T p : Event)) = _
  rw [h.optical_b,h.optical_gradient,h.optical_time,data_T]
  exact normal_part hb _ _

theorem optical_L : (h.optical θ).L p = P.L U (ι p) θ :=
  congrArg₂ (fun u v : Event => u + v) (data_T p) (h.optical_N θ p)

theorem optical_Lbar : (h.optical θ).Lbar p = P.B U (ι p) θ :=
  congrArg₂ (fun u v : Event => u - v) (data_T p) (h.optical_N θ p)

/-- The screen consists of the vectors `(0,X)` with X in `V^⊥`. -/
theorem optical_screen (X : Event) : X ∈ ((h.optical θ).screen.fibre p).plane ↔
    X.1 = 0 ∧ X.2 ∈ P.screen U (ι p) θ := by
  have hn := (P.n_pos (P.interior_mem p)).ne'
  change P.metric (ι p) (P.data.T p) X = 0 ∧ P.metric (ι p) ((h.optical θ).N p) X = 0 ↔ _
  rw [data_T,h.optical_N,P.T_pair (P.interior_mem p),P.metric_apply,Product.mem_screen]
  simp [hn]

theorem optical_proj (X : Event) : ((h.optical θ).screen.fibre p).proj X =
    ((0,P.proj U (ι p) θ X.2) : Event) := by
  have hj := P.jet_proj U θ (P.interior_mem p) X
  have hs := P.metric_symm (P.interior_mem p)
  let t : Event := P.data.T p
  let v : Event := (h.optical θ).N p
  rw [Screen.proj_apply]
  change X + P.metric (ι p) t X • t - P.metric (ι p) v X • v = _
  rw [show t = P.T (ι p) from data_T p,show v = (0,P.V U (ι p) θ) from h.optical_N θ p,
    hs (P.T (ι p)),hs (0,P.V U (ι p) θ)]
  exact hj

theorem optical_gamma (X Y : Event) :
    letI := tangent_finite A p
    Optical.bilinear ((h.optical θ).screen.gamma p) X Y =
      P.h (ι p) (P.proj U (ι p) θ X.2) (P.proj U (ι p) θ Y.2) := by
  letI := tangent_finite A p
  rw [ScreenField.gamma_apply,h.optical_proj,h.optical_proj]
  exact P.slice_pair _ _ _

/-- The screen metrics agree. -/
theorem optical_gamma_screen (X Y : P.screen U (ι p) θ) :
    letI := tangent_finite A p
    Optical.bilinear ((h.optical θ).screen.gamma p) ((0,X.val) : Event) ((0,Y.val) : Event) =
      P.gamma U (ι p) θ X Y := by
  letI := tangent_finite A p
  rw [h.optical_gamma]
  exact congrArg₂ (fun u v => P.h (ι p) u v) (Product.proj_screen X.property)
    (Product.proj_screen Y.property)

/-- The null second forms agree. -/
theorem optical_chi (X Y : Event) :
    letI := tangent_finite A p
    Optical.bilinear ((h.optical θ).chi p) X Y = P.chi U (ι p) θ X.2 Y.2 := by
  letI := tangent_finite A p
  have hL := (((h.optical θ).smooth_L.contMDiffAt (x := p) univ_mem).mdifferentiableAt (by simp))
  rw [Optical.Phase.chi_apply,h.optical_proj,h.optical_proj,
    interior_cov (y := fun q => P.L U q θ) hL (h.optical_L θ),Product.chi_apply]
  rfl

/-- The form κ of the optical function is `k(V,·)` on the slice. -/
theorem optical_kappa (X : Space) :
    (h.optical θ).kappa p X = P.k (ι p) (P.V U (ι p) θ) X := by
  rw [Optical.Phase.kappa,h.optical_N,interior_second]

theorem optical_kappa_screen {X : Space} (hX : X ∈ P.screen U (ι p) θ) :
    (h.optical θ).kappa p X = P.kappa U (ι p) θ X := by
  rw [h.optical_kappa,Product.kappa_apply,Product.proj_screen hX]

theorem optical_d : (h.optical θ).d p = P.d U (ι p) θ := by
  have hp := P.interior_mem p
  have hn : DifferentiableWithinAt ℝ (fun q => Real.log (P.n q)) P.slab (ι p) :=
    (P.smooth_n_on.log fun _ h => (P.n_pos h).ne').differentiableOn (by simp) _ hp
  rw [Optical.Phase.d,h.optical_N,h.optical_kappa,act,h.optical_N,
    interior_diff (f := Real.log ∘ P.data.lapseValue) hn Filter.EventuallyEq.rfl,
    ← P.a_apply hp]
  rfl

end Curvature.Optical.NormalizedPhase.Phase
