import Curvature.FIO.Branch.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Degree-one fields with compact spatial support

For Definition 26.2 and Lemma 26.3 (`st:fio-b:homogeneous-setting`,
`st:fio-b:regularization`), spatial differentiation preserves
homogeneity. The first frequency derivative has degree zero and
the second has degree minus one. The reduction to unit length
uses a positive dilation and never differentiates at the origin.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.FIO.Branch
open Angular (Sphere)
open Initial.Differentiate (unit unit_apply)

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Homogeneous (K : Set X) (f : X → X → E) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun z : X × X => f z.1 z.2) Ω
  zero : ∀ x, f x 0 = 0
  dilation : ∀ {s : ℝ}, 0 < s → ∀ x ξ, f x (s • ξ) = s • f x ξ
  exterior : ∀ x ∉ K, ∀ ξ, f x ξ = 0

def jets (j : ℕ) (f : X → X → E) (x ξ : X) := iteratedFDeriv ℝ j (fun y => f y ξ) x

namespace Homogeneous

variable {K : Set X} {f : X → X → E} (h : Homogeneous K f)
include h

theorem post (A : E →L[ℝ] G) : Homogeneous K (fun x ξ => A (f x ξ)) :=
  ⟨A.contDiff.comp_contDiffOn h.smooth,fun x => by rw [h.zero,map_zero],
    fun hs x ξ => by rw [h.dilation hs,map_smul],
    fun x hx ξ => by rw [h.exterior x hx,map_zero]⟩

theorem spatial (hk : IsCompact K) :
    Homogeneous K (fun x ξ => fderiv ℝ (fun y => f y ξ) x) := by
  refine ⟨spatial_smooth h.smooth,?_,?_,?_⟩
  · intro x
    simp only [h.zero,fderiv_const_apply]
  · intro s hs x ξ
    simp_rw [h.dilation hs]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun z => f z ξ) s) x
  · intro x hx ξ
    have he : (fun y => f y ξ) =ᶠ[𝓝 x] fun _ => 0 :=
      (hk.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => h.exterior y hy ξ
    rw [he.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]

theorem spatial_jet (hk : IsCompact K) (j : ℕ) : Homogeneous K (jets j f) := by
  induction j with
  | zero =>
    exact h.post (continuousMultilinearCurryFin0 ℝ X E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  | succ j ih =>
    exact (ih.spatial hk).post (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => X) E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem smooth_ξ (x : X) : ContDiffOn ℝ ∞ (f x) ({0}ᶜ : Set X) :=
  h.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨trivial,hz⟩

theorem differentiable (x : X) {ξ : X} (hξ : ξ ≠ 0) : DifferentiableAt ℝ (f x) ξ :=
  ((h.smooth_ξ x).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hξ)).differentiableAt
    (by simp)

theorem euler (x : X) {ξ : X} (hξ : ξ ≠ 0) : fderiv ℝ (f x) ξ ξ = f x ξ := by
  have hd : HasDerivAt (fun s : ℝ => s • ξ) ξ 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const ξ
  have ht := ((h.differentiable x (ξ := (1:ℝ) • ξ) (by rwa [one_smul])).hasFDerivAt
    ).comp_hasDerivAt 1 hd
  have he : (f x ∘ (fun s : ℝ => s • ξ)) =ᶠ[𝓝 1] (fun s => s • f x ξ) :=
    (lt_mem_nhds zero_lt_one).mono fun s hs => h.dilation hs x ξ
  have hv : HasDerivAt (fun s : ℝ => s • f x ξ) (f x ξ) 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1:ℝ)).smul_const (f x ξ)
  simpa only [one_smul] using ht.unique (hv.congr_of_eventuallyEq he)

theorem first_scale {s : ℝ} (hs : 0 < s) (x ξ : X) :
    fderiv ℝ (f x) (s • ξ) = fderiv ℝ (f x) ξ := by
  have he : (fun ζ => f x (s • ζ)) = (s • f x) := funext (h.dilation hs x)
  apply smul_right_injective _ hs.ne'
  change s • fderiv ℝ (f x) (s • ξ) = s • fderiv ℝ (f x) ξ
  rw [← fderiv_comp_smul,he,fderiv_const_smul_field]
  rfl

theorem second_scale {s : ℝ} (hs : 0 < s) (x ξ : X) :
    s • fderiv ℝ (fderiv ℝ (f x)) (s • ξ) = fderiv ℝ (fderiv ℝ (f x)) ξ := by
  have he : (fun ζ => fderiv ℝ (f x) (s • ζ)) = fderiv ℝ (f x) := funext (h.first_scale hs x)
  rw [← fderiv_comp_smul,he]

theorem first_outside (x : X) (hx : x ∉ K) (ξ : X) :
    fderiv ℝ (f x) ξ = 0 := by
  rw [show f x = fun _ => 0 from funext (h.exterior x hx),fderiv_const_apply]

theorem second_outside (x : X) (hx : x ∉ K) (ξ : X) :
    fderiv ℝ (fderiv ℝ (f x)) ξ = 0 := by
  rw [show fderiv ℝ (f x) = fun _ => 0 from funext (h.first_outside x hx),fderiv_const_apply]

theorem unit_bounds (hk : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ξ : X, ‖ξ‖ = 1 →
      ‖fderiv ℝ (f x) ξ‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (f x)) ξ‖ ≤ C := by
  have ha := frequency_smooth (f := f) h.smooth
  have hb := frequency_smooth (f := fun x => fderiv ℝ (f x)) ha
  have hc : IsCompact (K ×ˢ Metric.sphere (0:X) 1) := hk.prod (isCompact_sphere _ _)
  have hi : K ×ˢ Metric.sphere (0:X) 1 ⊆ Ω := by
    intro z hz
    refine ⟨trivial,?_⟩
    exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz.2).trans_ne one_ne_zero)
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (ha.continuousOn.mono hi)
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hb.continuousOn.mono hi)
  refine ⟨max 1 (max A B),le_max_left ..,fun x ξ hξ => ?_⟩
  by_cases hx : x ∈ K
  · have hh : (x,ξ) ∈ K ×ˢ Metric.sphere (0:X) 1 := ⟨hx,mem_sphere_zero_iff_norm.mpr hξ⟩
    exact ⟨(hA _ hh).trans (le_trans (le_max_left ..) (le_max_right ..)),
      (hB _ hh).trans (le_trans (le_max_right ..) (le_max_right ..))⟩
  simp only [h.first_outside x hx,h.second_outside x hx,norm_zero]
  refine ⟨zero_le_one.trans (le_max_left ..),?_⟩
  rw [ContinuousLinearMap.opNorm_zero]
  exact zero_le_one.trans (le_max_left ..)

theorem bounds (hk : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ξ : X, ξ ≠ 0 →
      ‖f x ξ‖ ≤ C * ‖ξ‖ ∧ ‖fderiv ℝ (f x) ξ‖ ≤ C ∧
        ‖ξ‖ * ‖fderiv ℝ (fderiv ℝ (f x)) ξ‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.unit_bounds hk
  refine ⟨C,hC,fun x ξ hξ => ?_⟩
  have he : ‖ξ‖ • (unit ξ).val = ξ := by
    rw [unit_apply hξ,smul_inv_smul₀ (norm_ne_zero_iff.mpr hξ)]
  have hs := norm_pos_iff.mpr hξ
  obtain ⟨ha,hb'⟩ := hb x (unit ξ).val (norm_eq_of_mem_sphere _)
  rw [← h.first_scale hs x,he] at ha
  rw [← h.second_scale hs x,he] at hb'
  have he' := norm_smul_of_nonneg hs.le (fderiv ℝ (fderiv ℝ (f x)) ξ)
  rw [he'] at hb'
  refine ⟨?_,ha,hb'⟩
  rw [← h.euler x hξ]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ha hs.le)

end Homogeneous

theorem Data.homogeneous (d : Data) (σ : Sign) : Homogeneous d.K (d.W σ) :=
  ⟨d.smooth_W σ,d.W_zero σ,fun hs => d.W_scale σ hs,fun _ hx => d.W_exterior σ hx⟩

end Curvature.FIO.Branch
