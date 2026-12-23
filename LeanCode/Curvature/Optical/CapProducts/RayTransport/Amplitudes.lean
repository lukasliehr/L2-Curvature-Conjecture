import Curvature.Aggregation.PhaseTransport.Transport
import Curvature.Optical.Buffer.Angular.PhaseBox
import Curvature.Optical.Buffer.Angular.ScalarIncrements
import Curvature.Optical.CapProducts.WeightedSources.Lengths

/-!
# The combined remainder is an amplitude

For Lemma `st:fd136-5:transport-coefficients`. In the normal labels jointly smooth fields are
continuous on the slab and all angles. The values of the combined remainder on constant vectors are
polynomials in such fields, since `g(a_ν,Δ) = d_ν - d_ω + k(N_ω,Δ)`. Hence the remainder is
continuous, and Borel and bounded on the fibres of the closed cap.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation (centreAccel gap_identities normalGap normalGap_L transportRemainder)
open Aggregation.PhaseTransport (cx joint_constant joint_lapse prodCov prodCov_apply prodCov_update
  remainder tensor_chart vector_chart vector_sub)
open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open Dispersive.Rays (joint_L joint_N joint_chi joint_d joint_diff joint_zeta)
open PhaseSlab (chiV_pair zetaV_pair)

variable {r : ℕ}

/-- A tensor field is continuous if its values on constant vectors are continuous. -/
theorem tensor_continuousOn {X : Type*} [TopologicalSpace X] {U : Set X}
    {T : X → (ℝ × Space) [×r]→L[ℝ] ℝ} (h : ∀ m, ContinuousOn (fun x => T x m) U) :
    ContinuousOn T U := by
  let b := finBasis ℝ (ℝ × Space)
  have h1 (x : X) : T x = ∑ I : Fin r → Fin (finrank ℝ (ℝ × Space)), T x (fun i => b (I i)) •
      prodCov fun i => LinearMap.toContinuousLinearMap (b.coord (I i)) := by
    ext m
    rw [_root_.sum_apply]
    conv_lhs => rw [show m = fun i => ∑ a, b.repr (m i) a • b a from
      funext fun i => (b.sum_repr (m i)).symm,(T x).map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    refine ((T x).map_smul_univ (fun i => b.repr (m i) (I i)) fun i => b (I i)).trans ?_
    rw [smul_apply,prodCov_apply,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  exact (continuousOn_finsetSum _ fun I _ => (h _).smul continuousOn_const).congr fun x _ => h1 x

variable {S Λ₀ : ℝ} (B : BufferSlab S Λ₀)

/-- A jointly smooth tensor field is continuous on the slab and all angles. -/
theorem joint_tensor_on {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : B.phase.JointTensor T) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => T z.1 z.2) (region S ×ˢ univ) := by
  have h := (tensor_chart hT (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (0:Space))).continuousOn
  refine (h.mono fun z hz => ⟨⟨⟨hz.1.1,mem_univ _⟩,mem_univ _,mem_univ _⟩,mem_univ _⟩).congr
    fun z _ => ?_
  change T z.1 z.2 = AngularGeometry.pull (frame (preferred z.1) z.1).inverse (T z.1 z.2)
  rw [PositivePhase.frame_id,ContinuousLinearMap.inverse_id,PositivePhase.pull_id]

/-- A jointly smooth vector field is continuous on the slab and all angles. -/
theorem joint_vector_on {Y : ℝ × Space → Sphere → ℝ × Space} (hY : B.phase.JointVector Y) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => Y z.1 z.2) (region S ×ˢ univ) := by
  have h := (vector_chart hY (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (0:Space))).continuousOn
  refine (h.mono fun z hz => ⟨⟨⟨hz.1.1,mem_univ _⟩,mem_univ _,mem_univ _⟩,mem_univ _⟩).congr
    fun z _ => ?_
  change Y z.1 z.2 = frame (preferred z.1) z.1 (Y z.1 z.2)
  rw [PositivePhase.frame_id]
  rfl

variable (Λ : ℝ) (ν : Sphere)

theorem gap_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => normalGap B.phase z.2 ν z.1)
    (region S ×ˢ univ) :=
  (joint_vector_on B (vector_sub (P := B.phase) joint_L
    (joint_constant (B.phase.smooth_L (mem_univ ν))))).congr fun _ _ => normalGap_L

theorem metric_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.metric z.1)
    (region S ×ˢ univ) :=
  (metric_contDiff B.slab).continuousOn.comp continuousOn_fst fun _ hz => ⟨hz.1.1,mem_univ _⟩

theorem lapse_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.n z.1)
    (region S ×ˢ univ) := PhaseSlab.joint_continuousOn (joint_lapse (P := B.phase))

/-- The value of a continuous family of forms on the increment and a constant vector. -/
theorem form_on {A : (ℝ × Space) × Sphere → Chart.Form (ℝ × Space)}
    (hA : ContinuousOn (fun z => two (A z)) (region S ×ˢ univ)) (Y : ℝ × Space) :
    ContinuousOn (fun z => A z (normalGap B.phase z.2 ν z.1) Y) (region S ×ˢ univ) := by
  have hv : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      (![normalGap B.phase z.2 ν z.1,Y] : Fin 2 → ℝ × Space)) (region S ×ˢ univ) :=
    continuousOn_pi.mpr (Fin.forall_fin_two.mpr ⟨gap_on B ν,continuousOn_const⟩)
  have h := hA.eval hv
  exact h.congr fun z _ => rfl

/-- Freeze the angle of a continuous field. -/
theorem freeze_on {F : Type*} [TopologicalSpace F] {f : (ℝ × Space) × Sphere → F}
    (hf : ContinuousOn f (region S ×ˢ univ)) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => f (z.1,ν)) (region S ×ˢ univ) := by
  have h : ContinuousOn (fun z : (ℝ × Space) × Sphere => (z.1,ν)) (region S ×ˢ univ) :=
    continuousOn_fst.prodMk continuousOn_const
  exact ContinuousOn.comp (g := f) (f := fun z : (ℝ × Space) × Sphere => (z.1,ν))
    (s := region S ×ˢ univ) (t := region S ×ˢ univ) hf h fun z hz => ⟨hz.1,mem_univ ν⟩

theorem chi_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => two (B.phase.jet z.1 z.2).chi)
    (region S ×ˢ univ) := joint_tensor_on B joint_chi

theorem chi_centre : ContinuousOn (fun z : (ℝ × Space) × Sphere => two (B.phase.jet z.1 ν).chi)
    (region S ×ˢ univ) := by
  have h := freeze_on ν (chi_on B)
  exact h

theorem zeta_on (Y : ℝ × Space) : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    (B.phase.jet z.1 z.2).zeta Y) (region S ×ˢ univ) := by
  have h := (joint_tensor_on B (joint_zeta (P := B.phase))).eval
    (continuousOn_const (c := (![Y] : Fin 1 → ℝ × Space)))
  exact h.congr fun z _ => rfl

theorem d_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => (B.phase.jet z.1 z.2).d)
    (region S ×ˢ univ) := PhaseSlab.joint_continuousOn (joint_d (P := B.phase))

theorem second_on : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    B.slab.k z.1 (B.phase.N z.1 z.2).2 (normalGap B.phase z.2 ν z.1).2) (region S ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.k z.1) (region S ×ˢ univ) :=
    ContinuousOn.comp (g := B.slab.k) (f := Prod.fst) (t := region S)
      B.second_contDiff.continuousOn continuousOn_fst fun z hz => hz.1
  have h2 := (joint_vector_on B (joint_N (P := B.phase))).snd
  exact (h1.clm_apply h2).clm_apply (gap_on B ν).snd

theorem accel_on : ContinuousOn (fun z : (ℝ × Space) × Sphere => B.slab.metric z.1
    (0,centreAccel B.phase z.1 ν) (normalGap B.phase z.2 ν z.1)) (region S ×ˢ univ) := by
  have h := ((freeze_on ν (d_on B)).sub (d_on B)).add (second_on B ν)
  refine h.congr fun z hz => ?_
  refine (gap_identities hz.1.1 (mem_univ z.2) (mem_univ ν)).2.2.symm.trans ?_
  have h4 : normalGap B.phase z.2 ν z.1 = ((0:ℝ),(normalGap B.phase z.2 ν z.1).2) :=
    Prod.ext (sub_zero _) rfl
  refine congrArg (fun r : ℝ => (B.phase.jet z.1 ν).d - (B.phase.jet z.1 z.2).d + r) ?_
  conv_lhs => rw [h4]
  rfl

/-- The covector `g(R_{ων},·)`. -/
theorem remainder_value {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) (Y : ℝ × Space) :
    B.slab.metric p (transportRemainder B.phase Λ θ ν p) Y = (B.slab.n p * √Λ) *
      (-((B.phase.jet p θ).chi (normalGap B.phase θ ν p) Y -
          (B.phase.jet p ν).chi (normalGap B.phase θ ν p) Y) +
        B.slab.metric p (0,centreAccel B.phase p ν) (normalGap B.phase θ ν p) *
          B.slab.metric p (normalGap B.phase θ ν p) Y +
        1/2 * B.slab.metric p (normalGap B.phase θ ν p) (normalGap B.phase θ ν p) *
          (B.phase.jet p θ).zeta Y) := by
  rw [← chiV_pair B.phase hp (mem_univ θ),← chiV_pair B.phase hp (mem_univ ν),
    ← zetaV_pair B.phase hp (mem_univ θ),transportRemainder]
  simp only [map_smul,map_add,map_neg,map_sub,_root_.smul_apply,_root_.add_apply,
    _root_.neg_apply,_root_.sub_apply,smul_eq_mul]

theorem remainder_pair (Y : ℝ × Space) : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
    B.slab.metric z.1 (transportRemainder B.phase Λ z.2 ν z.1) Y) (region S ×ˢ univ) := by
  have hZ := gap_on B ν
  have hg := (metric_on B).clm_apply hZ
  have h1 := form_on B ν (chi_on B) Y
  have h2 := form_on B ν (chi_centre B ν) Y
  have h4 := ((lapse_on B).mul (continuousOn_const (c := √Λ))).mul (((h1.sub h2).neg.add
    ((accel_on B ν).mul (hg.clm_apply (continuousOn_const (c := Y))))).add
      (((continuousOn_const (c := (1/2:ℝ))).mul (hg.clm_apply hZ)).mul (zeta_on B Y)))
  exact h4.congr fun z hz => remainder_value B Λ ν hz.1.1 z.2 Y

/-- The combined remainder is continuous on the slab and all angles. -/
theorem remainder_on {G : ℝ × Space → Sphere → ℝ} (hG : B.phase.JointFunction G) :
    ContinuousOn (fun z : (ℝ × Space) × Sphere => remainder (r := r) B.phase Λ ν G z.1 z.2)
      (region S ×ˢ univ) := by
  have hn := lapse_on B
  have h0 : ContinuousOn (fun z : (ℝ × Space) × Sphere => G z.1 z.2) (region S ×ˢ univ) :=
    PhaseSlab.joint_continuousOn hG
  have h1 : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      diff (Time.Domain.closedInterval B.pos) (fun q => G q z.2) z.1
        (B.phase.N z.1 ν - B.phase.N z.1 z.2)) (region S ×ˢ univ) :=
    (PhaseSlab.joint_continuousOn (joint_diff hG
      (vector_sub (joint_constant (B.phase.smooth_L (mem_univ ν))) joint_L))).congr fun z _ =>
        congrArg (diff _ (fun q => G q z.2) z.1) (normalGap_L (P := B.phase) (θ := ν) (ν := z.2))
  have h2 (Y : ℝ × Space) : ContinuousOn (fun z : (ℝ × Space) × Sphere =>
      Aggregation.PhaseTransport.slope B.phase Λ ν z.1 z.2 Y) (region S ×ˢ univ) :=
    ((metric_on B).clm_apply ((gap_on B ν).const_smul √Λ)).clm_apply continuousOn_const
  refine tensor_continuousOn fun m => ?_
  have h3 := ((hn.mul h1).mul (continuousOn_finsetProd Finset.univ fun i _ => h2 (m i))).add
    (h0.mul (continuousOn_finsetSum Finset.univ fun i _ => (remainder_pair B Λ ν (m i)).mul
      (continuousOn_finsetProd (Finset.univ.erase i) fun j _ => h2 (m j))))
  refine h3.congr fun z _ => ?_
  simp only [remainder,_root_.add_apply,_root_.smul_apply,_root_.sum_apply,prodCov_update,
    smul_eq_mul]
  rw [prodCov_apply]
  rfl

/-- A continuous tensor field on the slab and all angles is an amplitude. -/
theorem continuous_amplitude {q : FixedChoices} {η : ℝ} (D : FixedData q S η)
    {T : ℝ × Space → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hT : ContinuousOn (fun z : (ℝ × Space) × Sphere => T z.1 z.2) (region S ×ˢ univ)) :
    D.Amplitude fun p θ => cx (T p θ) where
  borel := by
    have h1 : Continuous fun z : ↥(region S) × D.cap => cx (T z.1 z.2) :=
      cx.continuous.comp (hT.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun z => ⟨z.1.2,mem_univ _⟩)
    exact h1.stronglyMeasurable
  bounded p hp := by
    have h1 : Continuous fun θ : Sphere => cx (T p θ) :=
      cx.continuous.comp (hT.comp_continuous (continuous_const.prodMk continuous_id)
        fun θ => ⟨hp,mem_univ _⟩)
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    exact ⟨C,fun θ _ => hC θ (mem_univ θ)⟩

end Curvature.Optical.CapProducts
