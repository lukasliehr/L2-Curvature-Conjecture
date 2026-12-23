import Curvature.Optical.Alignment.NormalEnergy
import Curvature.Optical.Alignment.ScreenEnergy
import Curvature.Optical.Alignment.Shear.Entries
import Curvature.Optical.Alignment.Shear.Lists
import Curvature.Optical.Alignment.Transport
import Curvature.Strategy.Provisional.Ordinary.FaceLinks

/-!
# The matrix coefficient of the shear equation

Step 3 of Lemma `st:fd115-3:shear`. The term `-n(C_vχ + χC_v + dC_v)` acts on the list of `C_v` by
the single matrix `n(χ + ½dγ)`. Its derivative row and its ray norm are of size η. The gradient of
the lapse is `n(κ - κ̄)`, and its product with the fields is estimated in `L²` by the planar `L⁴`
bounds on each slice.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open Dispersive.Rays (TransportedDatum)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open PlanarTransport (classical_multiplier)
open ScreenLists
open Sharp (slab time)
open Sharp.Euclidean (energy energy_finite_iff energy_of_ae M SliceGradient)
open Sharp.Frame (ListSpace SlabField Word)
open Sobolev (Gradient classicalGradient)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-! ### The smooth fields of the ordinary row -/

section Fields
variable (T : TransportedDatum S) (σ : Sign) (θ : Sphere)

theorem kappa_tensor : (T.phase σ).ScreenTensor θ (kappaField T σ θ) :=
  MassiveShear.screen_tensor (T := fun p θ => one ((T.phase σ).jet p θ).kappa)
    { smooth := .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_kappa hψ hθ⟩
      screen := fun _ hp _ hθ => ContinuousMultilinearMap.ext fun m =>
        ((T.phase σ).laws hp hθ).kappa_proj (m 0) } (mem_univ θ)

theorem kappaBar_tensor : (T.phase σ).ScreenTensor θ (kappaBarField T σ θ) :=
  MassiveShear.screen_tensor (T := fun p θ => one ((T.phase σ).jet p θ).U)
    { smooth := .of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_U hψ hθ⟩
      screen := fun _ hp _ hθ => ContinuousMultilinearMap.ext fun m =>
        ((T.phase σ).laws hp hθ).U_proj (m 0) } (mem_univ θ)

theorem second_tensor : (T.phase σ).ScreenTensor θ (secondField T σ θ) :=
  MassiveShear.screen_tensor (MassiveShear.eta_screen (T.phase σ)) (mem_univ θ)

theorem defect_tensor : (T.phase σ).ScreenTensor θ (defectField T σ θ) := by
  have h : (T.phase σ).ScreenField fun p θ =>
      Dispersive.Rays.scalar (ℝ × Space) ((T.phase σ).jet p θ).d :=
    ⟨Dispersive.Rays.joint_scalar Dispersive.Rays.joint_d,fun _ _ _ _ =>
      ContinuousMultilinearMap.ext fun _ => rfl⟩
  exact MassiveShear.screen_tensor h (mem_univ θ)

end Fields

/-! ### Lists which are smooth up to the caps -/

section Lists
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ × R₂ → E}
  {n : ℝ × R₂ → ℝ}

/-- The derivative row of a smooth list is part of its Euclidean energy. -/
theorem gradient_le_energy [FiniteDimensional ℝ E] (hf : ContDiffOn ℝ ∞ f 𝓧) :
    eLpNorm (slabGradient f) 2 (slab S) ≤ energy S f := by
  letI := FiniteDimensional.complete ℝ E
  by_cases h : energy S f < ⊤
  · obtain ⟨u,hu⟩ := (energy_finite_iff f).mp h
    have hg : SliceGradient S f u.dx := u.sliceGradient.congr hu.symm EventuallyEq.rfl
    have hm : AEStronglyMeasurable (slabGradient f) (slab S) :=
      strip_measurable (slabGradient_continuous u.pos hf)
    have he : eLpNorm (slabGradient f) 2 (slab S) = eLpNorm u.dx 2 (slab S) := by
      rw [← Sharp.tx_two hm,← Sharp.tx_two u.dx_mem.1,Sharp.tx,Sharp.tx]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hg.weak,ae_restrict_mem measurableSet_Icc] with t ht h
      have hw := (FixedFace.Traces.classical_weak ((slice_smooth hf h).of_le (by simp))).unique ht
      rw [show (↑(⊤ : TopologicalSpace.Opens R₂) : Set R₂) = univ from rfl,
        Measure.restrict_univ] at hw
      exact eLpNorm_congr_ae hw
    rw [he,energy_of_ae hu]
    exact (le_add_self.trans le_self_add).trans le_self_add
  · rw [not_lt_top_iff.mp h]
    exact le_top

/-- The derivative row of the product with a bounded scalar whose gradient has `L⁴` slices. -/
theorem lapsed_gradient [FiniteDimensional ℝ E] (hS : 0 < S) (hS₁ : S ≤ 1) (hn : ContDiffOn ℝ ∞ n 𝓧)
    (hf : ContDiffOn ℝ ∞ f 𝓧) (h₁ : ∀ z ∈ 𝓧, |n z| ≤ 1) {A B : ℝ≥0∞}
    (hA : ∀ t ∈ Icc 0 S, eLpNorm (fun y => slabGradient n (t,y)) 4 volume ≤ A)
    (hB : ∀ t ∈ Icc 0 S, eLpNorm (fun y => f (t,y)) 4 volume ≤ B) :
    eLpNorm (slabGradient fun z => n z • f z) 2 (slab S) ≤
      eLpNorm (slabGradient f) 2 (slab S) + B * A := by
  let g := fun z => ‖slabGradient f z‖
  let k := fun z => ‖f z‖ * ‖slabGradient n z‖
  have hg : AEStronglyMeasurable g (slab S) :=
    (strip_measurable (slabGradient_continuous hS hf)).norm
  have hk : AEStronglyMeasurable k (slab S) := (strip_measurable hf.continuousOn).norm.mul
    (strip_measurable (slabGradient_continuous hS hn)).norm
  have h : eLpNorm (slabGradient fun z => n z • f z) 2 (slab S) ≤ eLpNorm (g + k) 2 (slab S) := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [SlabData.ae_strip (S := S)] with z hz
    refine (gradient_smul_le (y := z.2) ((slice_smooth hn hz.1).differentiable (by simp) z.2)
      ((slice_smooth hf hz.1).differentiable (by simp) z.2)).trans
        ((add_le_add ?_ le_rfl).trans (le_abs_self _))
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁ z hz)
  refine h.trans ((eLpNorm_add_le hg hk one_le_two).trans (add_le_add ?_ ?_))
  · exact (eLpNorm_norm _).le
  · letI : ENNReal.HolderTriple 4 4 2 :=
      ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
    refine slab_two_le hk hS₁ fun t ht => ?_
    have m₁ : AEStronglyMeasurable (fun y => ‖f (t,y)‖) volume :=
      (slice_smooth hf ht).continuous.norm.aestronglyMeasurable
    have m₂ : AEStronglyMeasurable (fun y => ‖slabGradient n (t,y)‖) volume := by
      refine Continuous.aestronglyMeasurable (Continuous.norm ?_)
      exact continuousOn_univ.mp ((slabGradient_continuous hS hn).comp
        (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨ht,hy⟩)
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (r := 2) m₂ m₁).trans ?_
    rw [eLpNorm_norm,eLpNorm_norm]
    exact mul_le_mul' (hB t ht) (hA t ht)

omit [InnerProductSpace ℝ E] in
/-- Multiplication with a bounded scalar does not increase the ray norm. -/
theorem ray_bounded [NormedSpace ℝ E] (h₁ : ∀ z ∈ 𝓧, |n z| ≤ 1) :
    Sharp.Q S (fun z => n z • f z) ≤ Sharp.Q S f := by
  unfold Sharp.Q Sharp.xt
  refine eLpNorm_mono_enorm fun x => ?_
  rw [enorm_eq_self,enorm_eq_self]
  refine eLpNorm_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h₁ (t,x) ⟨ht,mem_univ x⟩)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {g : ℝ × R₂ → W}

theorem gradient_sum_le (L : W →L[ℝ] E) {f : R₂ → E} {g : R₂ → W} {y : R₂}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
    ‖classicalGradient (fun y => f y + L (g y)) y‖ ≤
      ‖classicalGradient f y‖ + ‖L‖ * ‖classicalGradient g y‖ := by
  let r : Gradient 2 E := WithLp.toLp 2 fun i => L (fderiv ℝ g y (Sobolev.axis i))
  have h : classicalGradient (fun y => f y + L (g y)) y = classicalGradient f y + r :=
    PiLp.ext fun i => by
      have hd : fderiv ℝ (fun y => f y + L (g y)) y = fderiv ℝ f y + L.comp (fderiv ℝ g y) :=
        (hf.hasFDerivAt.add (L.hasFDerivAt.comp y hg.hasFDerivAt)).fderiv
      change fderiv ℝ (fun y => f y + L (g y)) y (Sobolev.axis i) = _
      rw [hd]
      rfl
  have hr : ‖r‖ ≤ ‖L‖ * ‖classicalGradient g y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Sobolev.gradient_norm_sq,
      Sobolev.gradient_norm_sq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm _) 2
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add_right hr _)

theorem slab_gradient_sum [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (L : W →L[ℝ] E)
    (hS : 0 < S) (hf : ContDiffOn ℝ ∞ f 𝓧) (hg : ContDiffOn ℝ ∞ g 𝓧) :
    eLpNorm (slabGradient fun z => f z + L (g z)) 2 (slab S) ≤
      eLpNorm (slabGradient f) 2 (slab S) + ‖L‖ₑ * eLpNorm (slabGradient g) 2 (slab S) := by
  have mf : AEStronglyMeasurable (fun z => ‖slabGradient f z‖) (slab S) :=
    (strip_measurable (slabGradient_continuous hS hf)).norm
  have mg : AEStronglyMeasurable (fun z => ‖L‖ * ‖slabGradient g z‖) (slab S) :=
    (strip_measurable (slabGradient_continuous hS hg)).norm.const_mul _
  refine (eLpNorm_mono_ae (g := (fun z => ‖slabGradient f z‖) + fun z =>
    ‖L‖ * ‖slabGradient g z‖) ?_).trans ((eLpNorm_add_le mf mg one_le_two).trans
      (add_le_add (eLpNorm_norm _).le ?_))
  · filter_upwards [SlabData.ae_strip (S := S)] with z hz
    exact (gradient_sum_le L ((slice_smooth hf hz.1).differentiable (by simp) z.2)
      ((slice_smooth hg hz.1).differentiable (by simp) z.2)).trans (le_abs_self _)
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖L‖) (g := slabGradient g)
      (.of_forall fun z => ?_) 2).trans_eq (by rw [ofReal_norm])
    rw [Real.norm_of_nonneg (by positivity)]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ W] in
theorem ray_sum_le [NormedSpace ℝ E] [NormedSpace ℝ W] (L : W →L[ℝ] E)
    (hf : ContinuousOn f 𝓧) (hg : ContinuousOn g 𝓧) :
    Sharp.Q S (fun z => f z + L (g z)) ≤ Sharp.Q S f + ‖L‖ₑ * Sharp.Q S g := by
  unfold Sharp.Q Sharp.xt
  simp only [eLpNorm_exponent_top]
  refine eLpNormEssSup_le_of_ae_enorm_bound ?_
  filter_upwards [ae_le_eLpNormEssSup (f := fun x => eLpNorm (fun t => f (t,x)) 2 (time S))
    (μ := volume),ae_le_eLpNormEssSup (f := fun x => eLpNorm (fun t => g (t,x)) 2 (time S))
      (μ := volume)] with x h₁ h₂
  rw [enorm_eq_self] at h₁ h₂ ⊢
  have mf : AEStronglyMeasurable (fun t => f (t,x)) (time S) :=
    (hf.comp (continuousOn_id.prodMk continuousOn_const) fun t ht =>
      ⟨ht,mem_univ x⟩).aestronglyMeasurable measurableSet_Icc
  have mg : AEStronglyMeasurable (fun t => L (g (t,x))) (time S) :=
    (L.continuous.comp_continuousOn (hg.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht,mem_univ x⟩)).aestronglyMeasurable measurableSet_Icc
  refine (eLpNorm_add_le mf mg one_le_two).trans (add_le_add h₁ ?_)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖L‖) (g := fun t => g (t,x))
    (.of_forall fun t => L.le_opNorm _) 2).trans ?_
  rw [ofReal_norm]
  exact mul_le_mul_right h₂ _

omit [InnerProductSpace ℝ E] in
theorem ray_norm (f : ℝ × R₂ → E) : Sharp.Q S (fun z => ‖f z‖) = Sharp.Q S f := by
  unfold Sharp.Q Sharp.xt
  exact congrArg (fun k => eLpNorm k ⊤ volume) (funext fun x => eLpNorm_norm _)

end Lists

/-! ### The matrix -/

namespace ScreenLists

/-- The list of the screen metric. -/
def metricList : ListSpace 2 := WithLp.toLp 2 fun J => if J 0 = J 1 then 1 else 0

/-- The map `d ↦ ½dγ`. -/
def halfMetric : ListSpace 0 →L[ℝ] ListSpace 2 :=
  (1/2:ℝ) • (EuclideanSpace.proj (default : Word 0) : ListSpace 0 →L[ℝ] ℝ).smulRight metricList

/-- The action `C ↦ -(CN + NC)` of a matrix N. -/
def act : ListSpace 2 →L[ℝ] ListSpace 2 →L[ℝ] ListSpace 2 := -(compose.flip + compose)

theorem act_matrix (n : ℝ) (χ C : ListSpace 2) (d : ListSpace 0) :
    act (n • (χ + halfMetric d)) C =
      -(n • (compose C χ + compose χ C + d default • C)) := by
  have h₁ : compose C metricList = C := by
    ext J
    rw [compose_apply]
    change ∑ a, C ![J 0,a] * (if a = J 1 then 1 else 0) = _
    simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,word_two]
  have h₂ : compose metricList C = C := by
    ext J
    rw [compose_apply]
    change ∑ a, (if J 0 = a then 1 else 0) * C ![a,J 1] = _
    simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,word_two]
  have h₃ : halfMetric d = (d default / 2) • metricList := by
    change (1/2:ℝ) • (d default • metricList) = _
    rw [smul_smul]
    congr 1
    ring
  change -(compose C (n • (χ + halfMetric d)) + compose (n • (χ + halfMetric d)) C) = _
  rw [h₃]
  simp only [map_smul,map_add,smul_apply,add_apply,h₁,h₂]
  rw [← smul_add]
  congr 2
  module

end ScreenLists

namespace FaceSetting
variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {c : ℝ}
  (Q : FaceSetting C c K) {r : ℕ} {F : SlotField r}

theorem list_smooth (hF : (T.phase σ).ScreenTensor θ F) : ContDiffOn ℝ ∞ (Q.list F) 𝓧 :=
  Q.A.smooth_entries (planeField_smooth C c (tensor_smooth hF))

theorem list_defect (z : ℝ × R₂) : (Q.list (defectField T σ θ) z : ListSpace 0) default =
    ((T.phase σ).jet (C.face c z) θ).d :=
  Q.entries_apply (defectField T σ θ) z default

/-- The `L⁴` norm of each slice of a smooth screen field is bounded by its energy. -/
theorem list_four (hF : (T.phase σ).ScreenTensor θ F) {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => Q.list F (t,y)) 4 volume ≤
      ENNReal.ofReal (ScreenEnergy.traceFactor K 0 r) * faceE Q F := by
  by_cases h : faceE Q F < ⊤
  · obtain ⟨U,-,-,hU,hb⟩ := ScreenEnergy.slab_traces Heat.Bands.Cutoff.standard Q.A h
    refine le_trans ?_ hb
    refine le_trans ?_ (le_add_self (a := _))
    rw [← eLpNorm_congr_ae (hU (planeField_smooth C c (tensor_smooth hF)) t ht)]
    exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      eLpNorm (Sobolev.Hs.realPhysical (by norm_num) (U t)) 4 volume) t ht
  · rw [not_lt_top_iff.mp h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (ScreenEnergy.traceFactor_pos (Q.A.P 0).pos 0 r)).ne']
    exact le_top

/-- The ray norm of the component list. -/
theorem list_ray (F : SlotField r) : Sharp.Q S (Q.list F) = faceQ Q F := (ray_norm _).symm

end FaceSetting

private theorem eight (a b c d e f g h : ℝ≥0∞) : let s := a+b+c+d+e+f+g+h
    a ≤ s ∧ b ≤ s ∧ (c + d ≤ s) ∧ e ≤ s ∧ f ≤ s ∧ g ≤ s ∧ h ≤ s := by
  have h₇ : a+b+c+d+e+f+g ≤ a+b+c+d+e+f+g+h := le_self_add
  have h₆ : a+b+c+d+e+f ≤ a+b+c+d+e+f+g+h := le_self_add.trans h₇
  have h₅ : a+b+c+d+e ≤ a+b+c+d+e+f+g+h := le_self_add.trans h₆
  have h₄ : a+b+c+d ≤ a+b+c+d+e+f+g+h := le_self_add.trans h₅
  refine ⟨(le_self_add.trans (le_self_add.trans le_self_add)).trans h₄,
    (le_add_self.trans (le_self_add.trans le_self_add)).trans h₄,?_,le_add_self.trans h₅,
    le_add_self.trans h₆,le_add_self.trans h₇,le_add_self⟩
  have h₀ : c + d ≤ a+b+c+d := by
    rw [add_assoc (a+b)]
    exact le_add_self
  exact h₀.trans h₄

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The single terms of the ordinary row. -/
theorem rows : let Q := D.planar σ θ c
    faceE Q (chiField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceE Q (zetaField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceE Q (kappaField D.T σ θ) + faceE Q (kappaBarField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceE Q (secondField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceE Q (defectField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceQ Q (chiField D.T σ θ) ≤ ENNReal.ofReal (K*η) ∧
    faceQ Q (defectField D.T σ θ) ≤ ENNReal.ofReal (K*η) := by
  have h := D.ordinary σ θ c
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := eight (faceE (D.planar σ θ c) (chiField D.T σ θ))
    (faceE (D.planar σ θ c) (zetaField D.T σ θ)) (faceE (D.planar σ θ c) (kappaField D.T σ θ))
    (faceE (D.planar σ θ c) (kappaBarField D.T σ θ)) (faceE (D.planar σ θ c) (secondField D.T σ θ))
    (faceE (D.planar σ θ c) (defectField D.T σ θ)) (faceQ (D.planar σ θ c) (chiField D.T σ θ))
    (faceQ (D.planar σ θ c) (defectField D.T σ θ))
  exact ⟨h₁.trans h,h₂.trans h,h₃.trans h,h₄.trans h,h₅.trans h,h₆.trans h,h₇.trans h⟩

/-- The matrix `N = n(χ + ½dγ)` in the parallel frame. -/
def matrixList (z : ℝ × R₂) : ListSpace 2 := D.faceLapse σ θ c z •
  ((D.planar σ θ c).list (chiField D.T σ θ) z +
    ScreenLists.halfMetric ((D.planar σ θ c).list (defectField D.T σ θ) z))

theorem matrixList_smooth : ContDiffOn ℝ ∞ (D.matrixList σ θ c) 𝓧 :=
  (D.faceLapse_smooth σ θ c).smul (((D.planar σ θ c).list_smooth (chi_tensor D.T σ θ)).add
    (ScreenLists.halfMetric.contDiff.comp_contDiffOn
      ((D.planar σ θ c).list_smooth (defect_tensor D.T σ θ))))

end SlabData

/-! ### The bound of the matrix -/

/-- The cost of the `L⁴` slices of the gradient of the lapse. -/
def lapseFour (K : ℝ) : ℝ := √(2*K) * (ScreenEnergy.traceFactor K 0 1 * K)

/-- The constant of the matrix coefficient. -/
def matrixConstant (K : ℝ) : ℝ :=
  (Planar.componentCost K 0 2 + ‖ScreenLists.halfMetric‖ * Planar.componentCost K 0 0) * K +
    ((ScreenEnergy.traceFactor K 0 2 + ‖ScreenLists.halfMetric‖ * ScreenEnergy.traceFactor K 0 0) *
      K) * lapseFour K + (1 + ‖ScreenLists.halfMetric‖ * 1) * K

private theorem combine {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) {a b x : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : 0 ≤ x) : ENNReal.ofReal a * ENNReal.ofReal x +
      ‖L‖ₑ * (ENNReal.ofReal b * ENNReal.ofReal x) = ENNReal.ofReal ((a + ‖L‖ * b) * x) := by
  rw [← ofReal_norm L,← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul hb,
    ← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)

theorem faceLapse_four {t : ℝ} (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => slabGradient (D.faceLapse σ θ c) (t,y)) 4 volume ≤
      ENNReal.ofReal (lapseFour K * η) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one
  have h₁ := (D.planar σ θ c).list_four (kappa_tensor D.T σ θ) ht
  have h₂ := (D.planar σ θ c).list_four (kappaBar_tensor D.T σ θ) ht
  have hm {F : SlotField 1} (hF : (D.T.phase σ).ScreenTensor θ F) :
      AEStronglyMeasurable (fun y => ‖(D.planar σ θ c).list F (t,y)‖) volume :=
    (slice_smooth ((D.planar σ θ c).list_smooth hF) ht).continuous.norm.aestronglyMeasurable
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := √(2*K)) (g := (fun y =>
    ‖(D.planar σ θ c).list (kappaField D.T σ θ) (t,y)‖) + fun y =>
      ‖(D.planar σ θ c).list (kappaBarField D.T σ θ) (t,y)‖) (.of_forall fun y => ?_) 4).trans ?_
  · exact ((D.planar σ θ c).lapse_gradient_le (z := (t,y)) ⟨ht,mem_univ y⟩
      (D.faceLapse_le σ θ c ⟨ht,mem_univ y⟩)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _))
  · have hE := (D.rows σ θ c).2.2.1
    have ht₁ := (ScreenEnergy.traceFactor_pos hK 0 1).le
    have hx : 0 ≤ K*η := mul_nonneg hK.le D.range.1
    refine (mul_le_mul_right ((eLpNorm_add_le (hm (kappa_tensor D.T σ θ))
      (hm (kappaBar_tensor D.T σ θ)) (by norm_num)).trans ((add_le_add
        ((eLpNorm_norm _).trans_le h₁) ((eLpNorm_norm _).trans_le h₂)).trans_eq
          (mul_add _ _ _).symm)) _).trans ?_
    refine (mul_le_mul_right (mul_le_mul_right hE _) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul ht₁,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),lapseFour]
    congr 1
    ring

/-- The matrix coefficient is of size η in the coefficient class. -/
theorem matrix_bound : M S (D.matrixList σ θ c) ≤ ENNReal.ofReal (matrixConstant K * η) := by
  have hK : 0 < K := zero_lt_one.trans_le D.one
  have hx : 0 ≤ K*η := mul_nonneg hK.le D.range.1
  obtain ⟨e₁,-,-,-,e₂,q₁,q₂⟩ := D.rows σ θ c
  let Q := D.planar σ θ c
  let X := fun z => Q.list (chiField D.T σ θ) z +
    ScreenLists.halfMetric (Q.list (defectField D.T σ θ) z)
  have s₁ := Q.list_smooth (chi_tensor D.T σ θ)
  have s₂ := Q.list_smooth (defect_tensor D.T σ θ)
  have sX : ContDiffOn ℝ ∞ X 𝓧 := s₁.add (ScreenLists.halfMetric.contDiff.comp_contDiffOn s₂)
  have hG {r : ℕ} {F : SlotField r} (hF : (D.T.phase σ).ScreenTensor θ F)
      (h : faceE Q F ≤ ENNReal.ofReal (K*η)) : eLpNorm (slabGradient (Q.list F)) 2 (slab S) ≤
        ENNReal.ofReal (Planar.componentCost K 0 r) * ENNReal.ofReal (K*η) :=
    (gradient_le_energy (Q.list_smooth hF)).trans ((Q.A.component_energy _).trans
      (mul_le_mul_right h _))
  have g₁ : eLpNorm (slabGradient X) 2 (slab S) ≤ _ :=
    (slab_gradient_sum ScreenLists.halfMetric D.T.pos s₁ s₂).trans ((add_le_add
      (hG (chi_tensor D.T σ θ) e₁) (mul_le_mul_right (hG (defect_tensor D.T σ θ) e₂) _)).trans_eq
        (combine ScreenLists.halfMetric (Planar.componentCost_pos hK 0 2).le
          (Planar.componentCost_pos hK 0 0).le hx))
  have g₂ (t : ℝ) (ht : t ∈ Icc 0 S) : eLpNorm (fun y => X (t,y)) 4 volume ≤ ENNReal.ofReal
      ((ScreenEnergy.traceFactor K 0 2 + ‖ScreenLists.halfMetric‖ *
        ScreenEnergy.traceFactor K 0 0) * (K*η)) := by
    have m₁ : AEStronglyMeasurable (fun y => Q.list (chiField D.T σ θ) (t,y)) volume :=
      (slice_smooth s₁ ht).continuous.aestronglyMeasurable
    have m₂ : AEStronglyMeasurable (fun y => ScreenLists.halfMetric
        (Q.list (defectField D.T σ θ) (t,y))) volume :=
      (ScreenLists.halfMetric.continuous.comp (slice_smooth s₂ ht).continuous).aestronglyMeasurable
    refine (eLpNorm_add_le m₁ m₂ (by norm_num)).trans ?_
    rw [← combine ScreenLists.halfMetric (ScreenEnergy.traceFactor_pos hK 0 2).le
      (ScreenEnergy.traceFactor_pos hK 0 0).le hx]
    refine add_le_add ((Q.list_four (chi_tensor D.T σ θ) ht).trans (mul_le_mul_right e₁ _)) ?_
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖ScreenLists.halfMetric‖)
      (g := fun y => Q.list (defectField D.T σ θ) (t,y)) (.of_forall fun y =>
        ScreenLists.halfMetric.le_opNorm _) 4).trans ?_
    rw [ofReal_norm]
    exact mul_le_mul_right ((Q.list_four (defect_tensor D.T σ θ) ht).trans
      (mul_le_mul_right e₂ _)) _
  have g₃ : Sharp.Q S X ≤ ENNReal.ofReal ((1 + ‖ScreenLists.halfMetric‖ * 1) * (K*η)) := by
    refine (ray_sum_le ScreenLists.halfMetric s₁.continuousOn s₂.continuousOn).trans ?_
    rw [← combine ScreenLists.halfMetric zero_le_one zero_le_one hx,ENNReal.ofReal_one,one_mul,
      Q.list_ray,Q.list_ray]
    exact add_le_add q₁ (mul_le_mul_right q₂ _)
  have hn (z : ℝ × R₂) (hz : z ∈ 𝓧) := D.faceLapse_le σ θ c hz
  have hb := (add_le_add ((lapsed_gradient D.T.pos D.time (D.faceLapse_smooth σ θ c) sX hn
    (fun t ht => D.faceLapse_four σ θ c ht) g₂).trans (add_le_add_left g₁ _))
      ((ray_bounded (f := X) hn).trans g₃))
  have c₁ : 0 ≤ ‖ScreenLists.halfMetric‖ := norm_nonneg _
  have c₂ := (Planar.componentCost_pos hK 0 2).le
  have c₃ := (Planar.componentCost_pos hK 0 0).le
  have c₄ := (ScreenEnergy.traceFactor_pos hK 0 2).le
  have c₅ := (ScreenEnergy.traceFactor_pos hK 0 0).le
  have c₆ : 0 ≤ lapseFour K := mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (ScreenEnergy.traceFactor_pos hK 0 1).le hK.le)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg c₆ D.range.1)),← ENNReal.ofReal_add (add_nonneg
      (by positivity) (mul_nonneg (by positivity) (mul_nonneg c₆ D.range.1))) (by positivity)]
    at hb
  rw [(classical_multiplier D.T.pos (D.matrixList_smooth σ θ c)
    ((le_self_add.trans hb).trans_lt ENNReal.ofReal_lt_top)).2]
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hη : η * η ≤ η := mul_le_of_le_one_left D.range.1 D.range.2
  have hq := mul_le_mul_of_nonneg_left hη (by positivity : 0 ≤ (ScreenEnergy.traceFactor K 0 2 +
    ‖ScreenLists.halfMetric‖ * ScreenEnergy.traceFactor K 0 0) * K * lapseFour K)
  rw [matrixConstant]
  linarith

end SlabData

end Curvature.Optical.Alignment
