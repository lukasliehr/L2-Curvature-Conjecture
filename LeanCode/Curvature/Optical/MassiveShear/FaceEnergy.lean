import Curvature.Optical.CutTrace.Leaf
import Curvature.Optical.CutTrace.Positive.Entries
import Curvature.Optical.Massive.EnergySpace.Face
import Curvature.Optical.MassiveShear.FaceConnection
import Curvature.Optical.ParallelFrame.RaySup.Basic

/-!
# The energy of a screen tensor on a face and its trace

For `st:fd116-2:incoming`. The components of a smooth screen tensor in the parallel frame have
weak derivatives given by the screen derivatives along the sections and by `nD_L` in time. The
energy of the face therefore controls the component energy, whose trace lies in `H^{1/2}` on
every section.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space ChartPlane)
open Function (update)
open Heat.Parameter (Time)
open Massive (Small atTime)
open Sharp (X slab openSlab)
open Sharp.Frame (ListSpace Word Basis₂)

section Density

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] {μ : Measure α} {J : α → ℝ}

/-- Norms for a measure are controlled by the ones for a density which is at least one half. -/
theorem density_norm (hJ : ∀ᵐ x ∂μ, 1/2 ≤ J x) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (f : α → H) :
    eLpNorm f p μ ≤ 2 * eLpNorm f p (μ.withDensity fun x => ENNReal.ofReal (J x)) := by
  have hm : μ ≤ (2:ℝ≥0∞) • μ.withDensity fun x => ENNReal.ofReal (J x) := by
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [Measure.smul_apply,withDensity_apply _ hs,smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,← setLIntegral_one]
    refine lintegral_mono_ae ((ae_restrict_of_ae hJ).mono fun x hx => ?_)
    rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (eLpNorm_mono_measure f hm).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top hp',smul_eq_mul]
  refine mul_le_mul_left ?_ _
  have h₁ : (1/p).toReal ≤ 1 := by
    rw [one_div,ENNReal.toReal_inv]
    exact inv_le_one_of_one_le₀ ((ENNReal.toReal_one ▸ ENNReal.toReal_mono hp' hp))
  simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) h₁

theorem slab_measurable {S : ℝ} {f : ℝ × X → H} [SecondCountableTopologyEither (ℝ × X) H]
    (hf : ContinuousOn f (ClosedData.cylinder 0 S X)) : AEStronglyMeasurable f (slab S) := by
  rw [Sharp.slab_closed]
  exact hf.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)

end Density

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {K h η : ℝ}
    (hs : ∀ t, (atTime F.setting t).Bounds K h η) (hc : h+η ≤ (2*K)⁻¹) {z : ℝ × X}

/-- The plane of a face at a given time. -/
def slice (t : Time S) : Small K h η := ⟨⟨atTime F.setting t,hs t⟩,hc⟩

include hs hc

theorem density_range (hz : z ∈ ClosedData.cylinder 0 S X) :
    1/2 ≤ F.setting.J z ∧ F.setting.J z ≤ 2 := by
  have h := (F.slice hs hc ⟨z.1,hz.1⟩).J_range z.2
  rwa [show (F.slice hs hc ⟨z.1,hz.1⟩).J z.2 = F.setting.J z from
    Massive.atTime_J F.setting ⟨z.1,hz.1⟩ z.2] at h

theorem slab_bulk {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : ℝ × Space → ℝ) :
    eLpNorm (g ∘ F.Φ) p (slab S) ≤ 2 * F.bulk p g :=
  density_norm ((RaySup.mem_strip S).mono fun _ hz =>
    (F.density_range hs hc hz).1) hp hp' _

theorem volume_leaf {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤) (g : ℝ × Space → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 S) : eLpNorm (fun y => g (F.Φ (t,y))) p volume ≤ 2 * F.leaf p g t :=
  density_norm (Eventually.of_forall fun y =>
    (F.density_range hs hc (z := (t,y)) (ClosedData.mem (p := (t,y)) ht)).1) hp hp' _

omit hs hc

section Rows

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : G.phase.ScreenTensor θ T)
include hT

theorem comp_contDiffOn : ContDiffOn ℝ ∞ (F.comp T) (ClosedData.cylinder 0 S X) :=
  (contDiffOn_piLp 2).mpr fun w _ hz => F.comp_smooth hz hT w

variable (hz : z ∈ ClosedData.cylinder 0 S X)
include hz

/-- In time the components have the derivative `nD^P_L T`. -/
theorem comp_time (w : Word r) :
    fderivWithin ℝ (fun y => F.comp T y w) (ClosedData.cylinder 0 S X) z (1,0) =
      G.slab.n (F.Φ z) * F.comp (fun p => G.phase.DP θ T p (G.phase.L p θ)) z w := by
  rw [F.comp_deriv hz hT,F.tangent_time hz]
  simp only [F.frameConn_time hz,zero_mul,Finset.sum_const_zero,add_zero]
  have h : G.phase.DP θ T (F.Φ z) (G.slab.n (F.Φ z) • G.phase.L (F.Φ z) θ) =
      G.slab.n (F.Φ z) • G.phase.DP θ T (F.Φ z) (G.phase.L (F.Φ z) θ) := by
    ext m
    simp only [PositivePhase.DP,pull_apply,map_smul,smul_apply]
  rw [h]
  rfl

/-- The rows of the covariant gradient are the components of the section derivative. -/
theorem comp_row (i : Fin 2) (w : Word r) :
    Massive.FaceTraces.Inputs.row F.setting (F.comp T) i z w =
      G.phase.DP θ T (F.Φ z) (F.E z i) fun i => F.E z (w i) := by
  obtain ⟨t,y⟩ := z
  have hd := F.comp_deriv hz hT (0,F.e t y i) w
  rw [F.tangent_space hz] at hd
  have hu : DifferentiableWithinAt ℝ (F.comp T) (ClosedData.cylinder 0 S X) (t,y) :=
    (F.comp_contDiffOn hT (t,y) hz).differentiableWithinAt (by simp)
  have hw : DifferentiableWithinAt ℝ (fun y => F.comp T y w) (ClosedData.cylinder 0 S X) (t,y) :=
    (F.comp_smooth hz hT w).differentiableWithinAt (by simp)
  have h₁ := (fderiv_section hz.1 hu (F.e t y i)).1
  have h₂ : fderiv ℝ (fun x => F.comp T (t,x)) y (F.e t y i) w =
      fderiv ℝ (fun x => F.comp T (t,x) w) y (F.e t y i) := by
    have h : HasFDerivAt (fun x => F.comp T (t,x) w) _ y :=
      ((EuclideanSpace.proj w : ListSpace r →L[ℝ] ℝ).hasFDerivAt).comp y h₁
    rw [h.fderiv,h₁.fderiv]
    rfl
  have h₃ := (fderiv_section hz.1 hw (F.e t y i)).2
  have h₄ : Massive.FaceTraces.Inputs.row F.setting (F.comp T) i (t,y) w =
      fderiv ℝ (fun x => F.comp T (t,x)) y (F.e t y i) w -
        Hodge.Components.action (fun j k => Massive.FaceTraces.Inputs.connection F.setting i j k
          (t,y)) (F.comp T (t,y)) w := rfl
  rw [h₄,Hodge.Components.action_apply,h₂,← h₃,hd]
  have h₅ (k : Fin r) (j : Fin 2) : F.frameConn (t,y) (0,F.e t y i) (w k) j =
      Massive.FaceTraces.Inputs.connection F.setting i j (w k) (t,y) :=
    F.frameConn_space ⟨t,hz.1⟩ y _ _ _
  simp only [h₅,smul_eq_mul,add_sub_cancel_right]
  rfl

theorem norm_gradient : ‖Massive.FaceTraces.Inputs.grad F.setting (F.comp T) z‖ =
    G.mag θ (G.phase.nabla θ T) (F.Φ z) := by
  have hp : (F.Φ z).1 ∈ Icc 0 S := hz.1
  have hS := F.screenPair hz
  refine Eq.trans ?_ (F.norm_comp hz (G.phase.nabla θ T))
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    sum_slot 0,Finset.sum_comm]
  simp only [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  refine congrArg (‖·‖^2) ((F.comp_row hT hz i w).trans ?_)
  rw [F.comp_apply,PositivePhase.nabla_apply]
  have h₀ : F.E z ((0 : Fin (r+1)).insertNth (α := fun _ => Fin 2) i w 0) = F.E z i := by simp
  rw [h₀,hS.fix hp (mem_univ θ)]
  refine congrArg _ (funext fun j => ?_)
  simp [Fin.tail]

end Rows

section Energy

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ} (hT : G.phase.ScreenTensor θ T)
    (hn : ∀ z ∈ ClosedData.cylinder 0 S X, G.slab.n (F.Φ z) ∈ Icc K⁻¹ K)

/-- The time derivative of the components. -/
def timeRow {r : ℕ} (T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ) (z : ℝ × X) : ListSpace r :=
  G.slab.n (F.Φ z) • F.comp (fun p => G.phase.DP θ T p (G.phase.L p θ)) z

include hT

theorem timeRow_eq (hz : z ∈ ClosedData.cylinder 0 S X) :
    F.timeRow T z = fderivWithin ℝ (F.comp T) (ClosedData.cylinder 0 S X) z (1,0) := by
  have hu := ((F.comp_contDiffOn hT z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  refine PiLp.ext fun w => ?_
  have h : HasFDerivWithinAt (fun y => F.comp T y w) _ (ClosedData.cylinder 0 S X) z :=
    ((EuclideanSpace.proj w : ListSpace r →L[ℝ] ℝ).hasFDerivAt).comp_hasFDerivWithinAt z hu
  have h' := (F.comp_time hT hz w).symm
  rw [h.fderivWithin ((F.along hz).src z hz)] at h'
  exact h'

theorem timeRow_continuous : ContinuousOn (F.timeRow T) (ClosedData.cylinder 0 S X) := by
  have hu : UniqueDiffOn ℝ (ClosedData.cylinder 0 S X) :=
    (F.along (z := (0,0)) ⟨left_mem_Icc.mpr G.pos.le,mem_univ _⟩).src
  exact (((F.comp_contDiffOn hT).continuousOn_fderivWithin hu (by simp)).clm_apply
    continuousOn_const).congr fun z hz => F.timeRow_eq hT hz

include hs hc hn

theorem comp_norms : eLpNorm (F.comp T) 2 (slab S) ≤ 2 * F.bulk 2 (G.mag θ T) ∧
    eLpNorm (Massive.FaceTraces.Inputs.grad F.setting (F.comp T)) 2 (slab S) ≤
      2 * F.bulk 2 (G.mag θ (G.phase.nabla θ T)) ∧
    eLpNorm (F.timeRow T) 2 (slab S) ≤ ENNReal.ofReal K *
      (2 * F.bulk 2 (G.mag θ fun p => G.phase.DP θ T p (G.phase.L p θ))) := by
  have hm := RaySup.mem_strip S
  have hb (g : ℝ × Space → ℝ) := F.slab_bulk hs hc (p := 2) (by norm_num) (by norm_num) g
  have hg {k : ℕ} (T : ℝ × Space → (ℝ × Space) [×k]→L[ℝ] ℝ) (p : ℝ × Space) : 0 ≤ G.mag θ T p :=
    G.phase.size_nonneg _
  refine ⟨le_trans (eLpNorm_congr_norm_ae (hm.mono fun z hz => ?_)).le (hb _),
    le_trans (eLpNorm_congr_norm_ae (hm.mono fun z hz => ?_)).le (hb _),
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.mono fun z hz => ?_) 2).trans
      (mul_le_mul_right (hb _) _)⟩
  · rw [F.norm_comp hz]
    exact (Real.norm_of_nonneg (hg T (F.Φ z))).symm
  · rw [F.norm_gradient hT hz]
    exact (Real.norm_of_nonneg (hg (G.phase.nabla θ T) (F.Φ z))).symm
  · have h := hn z hz
    have hK : 0 ≤ G.slab.n (F.Φ z) := (G.slab.positive _ hz.1 _).le
    rw [timeRow,norm_smul,Real.norm_of_nonneg hK,F.norm_comp hz]
    refine mul_le_mul h.2 (le_of_eq (Real.norm_of_nonneg (hg (fun p => G.phase.DP θ T p
      (G.phase.L p θ)) (F.Φ z))).symm) (G.phase.size_nonneg _) (hK.trans h.2)

/-- A smooth screen tensor of finite energy on the face has component energy data. -/
def energyData (hE : F.energy T < ⊤) : F.setting.EnergyData (F.comp T) where
  dt := F.timeRow T
  dx := Massive.FaceTraces.Inputs.grad F.setting (F.comp T)
  mem := by
    rw [energy,ENNReal.add_lt_top,ENNReal.add_lt_top] at hE
    exact ⟨slab_measurable (F.comp_contDiffOn hT).continuousOn,(F.comp_norms hs hc hT hn).1.trans_lt
      (ENNReal.mul_lt_top (by simp) hE.1.1)⟩
  time_mem := by
    rw [energy,ENNReal.add_lt_top] at hE
    exact ⟨slab_measurable (F.timeRow_continuous hT),(F.comp_norms hs hc hT hn).2.2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) hE.2))⟩
  space_mem := by
    rw [energy,ENNReal.add_lt_top,ENNReal.add_lt_top] at hE
    exact ⟨slab_measurable (Massive.FaceTraces.Inputs.grad_smooth F.setting
      (F.comp_contDiffOn hT)).continuousOn,(F.comp_norms hs hc hT hn).2.1.trans_lt
        (ENNReal.mul_lt_top (by simp) hE.1.2)⟩
  time_weak := by
    have hu : ContDiffOn ℝ 1 (F.comp T) (openSlab S) :=
      ((F.comp_contDiffOn hT).mono Planar.open_subset).of_le (by simp)
    letI : (volume : Measure (ℝ × X)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    refine (Sobolev.hasWeakDeriv_of_contDiffOn hu (1,0)).congr EventuallyEq.rfl
      ((ae_restrict_mem (openSlab S).isOpen.measurableSet).mono fun z hz => ?_)
    have hz' : ClosedData.cylinder 0 S X ∈ 𝓝 z :=
      mem_of_superset ((openSlab S).isOpen.mem_nhds hz) Planar.open_subset
    change fderiv ℝ (F.comp T) z (1,0) = F.timeRow T z
    rw [F.timeRow_eq hT (Planar.open_subset hz),fderivWithin_of_mem_nhds hz']
  space_weak := Massive.FaceTraces.Inputs.weak_space F.setting (F.comp_contDiffOn hT)

/-- The component energy is controlled by the energy of the face and the norm of the cap. -/
theorem energy_setting (hK : 1 ≤ K) :
    F.setting.energy (F.comp T) ≤ ENNReal.ofReal (2*K) * (F.energy T + F.capHalf T) := by
  by_cases hE : F.energy T < ⊤
  swap
  · rw [not_lt_top_iff.mp hE,top_add,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
    exact le_top
  let D := F.energyData hs hc hT hn hE
  have hv := D.cap_classical (F.comp_contDiffOn hT).continuousOn
  have hcap : F.setting.capSize (D.value 0) = F.capHalf T := by
    rw [Hodge.Setting.capSize,capHalf]
    by_cases hm : MemLp (fun y => F.comp T (0,y)) 2 (F.setting.area 0)
    · rw [dif_pos hm,dif_pos ((memLp_congr_ae hv).mpr hm)]
      exact congrArg _ (MemLp.toLp_congr _ _ hv)
    · rw [dif_neg hm,dif_neg fun h => hm ((memLp_congr_ae hv).mp h)]
  have hn := F.comp_norms hs hc hT hn
  have h₂ : (2:ℝ≥0∞) ≤ ENNReal.ofReal (2*K) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h₃ : ENNReal.ofReal K * 2 = ENNReal.ofReal (2*K) := by
    rw [mul_comm,ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  have h₄ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (2*K) := le_trans (by norm_num) h₂
  rw [(F.setting.sizes D).2,Hodge.Setting.EnergyData.size,hcap,Hodge.Setting.EnergyData.bulk,
    energy,mul_add,mul_add,mul_add]
  refine add_le_add (add_le_add (add_le_add (hn.1.trans (mul_le_mul_left h₂ _))
    (hn.2.1.trans (mul_le_mul_left h₂ _))) (hn.2.2.trans (le_of_eq ?_))) ?_
  · rw [← mul_assoc,h₃]
  · simpa using mul_le_mul_left h₄ (F.capHalf T)

end Energy

section Trace

variable {t : ℝ} (ht : t ∈ Icc 0 S)
include ht

/-- Smooth functions on the slab are continuous along the sections of the face. -/
theorem section_continuous {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Time.Domain.closedInterval G.pos) Space f) :
    Continuous fun y => f (F.Φ (t,y)) := by
  have h : ContinuousOn F.Φ (ClosedData.cylinder 0 S X) :=
    fun z hz => (F.along hz).chart.continuousWithinAt
  have hx : Continuous fun y : X => F.Φ (t,y) :=
    h.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨ht,mem_univ _⟩
  exact (PositivePhase.slice_smooth hf ht).continuous.comp (continuous_snd.comp hx)

variable {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}

theorem section_smooth (hT : G.phase.ScreenTensor θ T) (w : Word r) :
    ContDiff ℝ ∞ fun y => F.comp T (t,y) w := by
  have h : ContDiffOn ℝ ∞ (fun z => F.comp T z w) (ClosedData.cylinder 0 S X) :=
    fun _ hz => F.comp_smooth hz hT w
  exact contDiffOn_univ.mp (h.comp (contDiffOn_const.prodMk contDiffOn_id)
    fun y _ => ⟨ht,mem_univ _⟩)

include hs hc

/-- A sectional bound of a scalar controls its fourth power on the plane. -/
theorem scalar_four {f : ℝ × Space → ℝ} {B : ℝ} (hB : F.sectional f ≤ ENNReal.ofReal B) :
    eLpNorm (fun y => f (F.Φ (t,y))) 4 volume ≤ ENNReal.ofReal (2*B) := by
  have h : F.leaf 4 f t ≤ ENNReal.ofReal B := le_trans (le_add_self.trans
    (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => F.leaf 2 f t + F.leaf 4 f t) t ht)) hB
  rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
  exact (F.volume_leaf hs hc (by norm_num) (by norm_num) f ht).trans (mul_le_mul_right h _)

/-- A sectional bound of a tensor controls the fourth powers of its components. -/
theorem comp_four {B : ℝ} (hB : F.sectional (G.mag θ T) ≤ ENNReal.ofReal B) (w : Word r) :
    eLpNorm (fun y => F.comp T (t,y) w) 4 volume ≤ ENNReal.ofReal (2*B) := by
  have h := F.scalar_four hs hc ht (f := G.mag θ T) hB
  refine le_trans (eLpNorm_mono_real fun y => ?_) h
  exact (PiLp.norm_apply_le (F.comp T (t,y)) w).trans
    (F.norm_comp (z := (t,y)) ⟨ht,mem_univ _⟩ T).le

end Trace

/-- The constant of the trace of a screen tensor. -/
def traceConstant (K : ℝ) (r : ℕ) : ℝ :=
  Sharp.ProductEnvelope.cost * (35 * (Massive.EnergySpace.smoothCost (4*K) r * (2*K)))

include hs hc in
/-- The components of a screen tensor of small energy are small in `H^{1/2} ∩ L⁴` on every
section, the caps included. -/
theorem comp_leafBound {r : ℕ} {T : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : G.phase.ScreenTensor θ T)
    (hn : ∀ z ∈ ClosedData.cylinder 0 S X, G.slab.n (F.Φ z) ∈ Icc K⁻¹ K) (hK : 1 ≤ K) {B : ℝ}
    (hB₀ : 0 ≤ B) (hB : F.energy T + F.capHalf T ≤ ENNReal.ofReal B) {t : ℝ} (ht : t ∈ Icc 0 S)
    (w : Word r) : CutTrace.LeafBound (fun y => F.comp T (t,y) w) (traceConstant K r * B) := by
  let L : Massive.EnergySpace.Leaves K h η S Space Space := ⟨F.setting,hs⟩
  have hu := F.comp_contDiffOn hT
  have hp := (Massive.EnergySpace.smoothCost_pos (4*K) r).le
  have he : Sharp.Euclidean.energy S (F.comp T) ≤
      ENNReal.ofReal (Massive.EnergySpace.smoothCost (4*K) r * (2*K*B)) := by
    rw [ENNReal.ofReal_mul hp,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K)]
    exact (Massive.EnergySpace.smooth_leaves L hc hu).1.trans (mul_le_mul_right
      ((F.energy_setting hs hc hT hn hK).trans (mul_le_mul_right hB _)) _)
  have hi : Sharp.Euclidean.InEnergy S (F.comp T) := by
    by_contra hi
    rw [Sharp.Euclidean.energy_outside hi] at he
    exact ENNReal.ofReal_lt_top.not_ge he
  obtain ⟨u,hv⟩ := hi
  rw [Sharp.Euclidean.energy_of_ae hv,u.size_complex,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  obtain ⟨a,ha,hb⟩ := CutTrace.half_list u ht
  have hh : ⇑(Sobolev.Hs.realPhysical (by norm_num) a) =ᵐ[MeasureTheory.volume]
      fun y => F.comp T (t,y) := by
    rw [ha]
    exact Massive.EnergySpace.classical u hv.symm hu.continuousOn ht
  refine (CutTrace.LeafBound.of_positive (F.section_smooth ht hT w)
    (CutTrace.scalar_positive (by norm_num) a (hb.trans (mul_le_mul_of_nonneg_left he
      (by norm_num))) hh w)).mono (le_of_eq ?_)
  rw [traceConstant]
  ring

end Face

end Curvature.Optical.MassiveShear
