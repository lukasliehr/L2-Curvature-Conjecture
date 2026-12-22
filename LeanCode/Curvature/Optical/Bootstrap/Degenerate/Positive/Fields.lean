import Curvature.Optical.Bootstrap.Frame

/-!
# Vanishing of the positive-duration fields at zero size

For `st:fd112-2:zero`, use the parallel components of the auxiliary
positive-size selection. All norm estimates used to prove vanishing
come from the original zero-size hypotheses.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Degenerate

open Sharp (X Cutoff slab openSlab)
open Sharp.Frame (SlabField Smooth)
open Heat (Profiles)
open Planar (strip)
open Angular (Space)

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    (A : Selection C p K₀ h η s)

theorem eq_zero {V : Type*} [NormedAddCommGroup V] {f : PlaneEvent → V}
    (hs : 0 < s) (hf : ContinuousOn f (strip s))
    (h : eLpNorm f 2 (slab s) ≤ 0) : EqOn f 0 (strip s) := by
  have hm : AEStronglyMeasurable f (slab s) := by
    rw [Sharp.slab_closed]
    exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
  have he := (eLpNorm_eq_zero_iff hm two_ne_zero).mp (le_antisymm h bot_le)
  rw [Sharp.slab_open] at he
  have hsub : (openSlab s : Set _) ⊆ strip s := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hd : strip s ⊆ closure (openSlab s : Set _) := by
    change strip s ⊆ closure (Ioo 0 s ×ˢ (univ : Set X))
    rw [closure_prod_eq,closure_Ioo hs.ne,closure_univ]
  exact (Measure.eqOn_open_of_ae_eq he (openSlab s).isOpen (hf.mono hsub)
    continuousOn_const).of_subset_closure hf continuousOn_const hsub hd

theorem tensor_zero {q : ℕ} {F : SlabField 0 q} (hf : Smooth s F)
    (h : A.broad.E₁ F ≤ ENNReal.ofReal (K₀*0)) : EqOn F 0 (strip s) := by
  rw [mul_zero,ENNReal.ofReal_zero,← A.planar_bulk] at h
  have hh : eLpNorm (A.planar.entries F) 2 (slab s) ≤ 0 :=
    (A.planar.two_eq F).symm.trans_le (le_add_self.trans h)
  have he := eq_zero A.duration (A.planar.smooth_entries hf).continuousOn hh
  intro z hz
  apply (Sharp.Frame.components (A.planar.e z.1 z.2) 0 q).injective
  rw [Pi.zero_apply,map_zero]
  exact he hz

theorem rho_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.ρ 0 (strip s) := by
  have hj : ∀ᵐ z ∂slab s, K₀⁻¹ ≤ A.setting.J z ∧ A.setting.J z ≤ K₀ :=
    (RaySup.mem_strip s).mono fun _ hz => A.density hz
  have hh := (Sharp.Frame.norm_bounds (zero_lt_one.trans_le A.input.one) hj A.setting.ρ 2).2
  have he := hh.trans (mul_le_mul_right h0.rho _)
  rw [mul_zero,mul_zero,ENNReal.ofReal_zero,mul_zero] at he
  exact eq_zero A.duration (A.assumptions.rho_continuous (CutTrace.rows A.setting)) he

theorem chi_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.χ 0 (strip s) :=
  tensor_zero A (CutTrace.chi_smooth A.setting) h0.chi

theorem zeta_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.zeta 0 (strip s) :=
  tensor_zero A A.setting.zeta_smooth h0.zeta

theorem kappaBar_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.kappaBar 0 (strip s) :=
  tensor_zero A A.setting.kappaBar_smooth h0.kappaBar

theorem defect_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.defect 0 (strip s) := by
  have he := tensor_zero A A.defect_smooth h0.defect
  intro z hz
  have hh := congrArg (Tensor.scalarEquiv X) (he hz)
  simpa only [scalarField,LinearEquiv.apply_symm_apply,Pi.zero_apply,map_zero] using hh

theorem tau_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.τ 0 (strip s) := by
  intro z hz
  rw [Hodge.Geometry.τ,A.setting.tr_eq hz (A.setting.ortho hz),chi_zero A h0 hz]
  simp [bilinear_apply,value]

theorem w_zero (h0 : A.B.Bounds A.z p h 0) : EqOn A.setting.w 0 (strip s) := by
  intro z hz
  have he : (fun y => A.setting.τ (z.1,y)) = fun _ => (0:ℝ) :=
    funext fun _ => tau_zero A h0 (ClosedData.mem hz.1)
  apply (Tensor.oneFormEquiv X).injective
  apply LinearMap.ext
  intro v
  rw [Hodge.Geometry.w,BroadFace.Chart.dP_apply,he,fderiv_const_apply,zero_apply,Pi.zero_apply,
    map_zero,LinearMap.zero_apply]

end Curvature.Optical.Bootstrap.Degenerate
