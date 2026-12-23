import Curvature.Optical.CapProducts.DiskJets
import Curvature.Optical.CapProducts.Slots
import Curvature.Optical.PhaseSlab.AngularLengths

/-!
# The comparison of the normal increment on a fixed cap

For Lemma `st:fd136-4:tensor`. In the inner region the scaled increment `w_ω` is compared with the
linear expression `W_ω = √Λ J_ν(ω-ν)` at the centre, and outside `W_ω = w_ω`. On the cap both have
length at most `Hc_*`, and their difference is at most `Hηc_*δ` on the own sections. Every component
of W is `√Λ` times a smooth function of the angle which is bounded by `H|ω-ν|` and has first and
second round derivatives bounded by H. So it has a fixed order and the size `2Hc_*` in the disk of
radius `2δ`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere planeAt)
open Buffer Buffer.FixedData
open Chart (Form)
open Dispersive (angularD)
open Initial.CapArea (Frame Plane chart)
open PhaseSlab (roundH length₁ length₂ planeBasis normalD normalH joint_continuous joint_b
  du_joint du_pair)
open Sobolev (axis)

/-! ### Functionals of maps with a bounded square sum -/

section Functionals

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : Sphere}

theorem functional_basis (e : OrthonormalBasis ι ℝ E) (m : E →L[ℝ] ℝ) (v : E) :
    m v ^ 2 ≤ (∑ i, m (e i) ^ 2) * ‖v‖ ^ 2 := by
  have h1 : m v = ∑ i, ⟪e i,v⟫ * m (e i) := by
    conv_lhs => rw [← e.sum_repr' v]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [e.sum_sq_inner_right v,mul_comm]

/-- A functional which is bounded by the form Q has a bounded composition with a linear map on the
plane. -/
theorem functional_first {Q : Form V} {m : V →L[ℝ] ℝ} (h : ∀ x, m x ^ 2 ≤ Q x x)
    (A : planeAt θ →L[ℝ] V) (v : planeAt θ) : |m (A v)| ≤ length₁ Q A * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (by unfold length₁; positivity)
  have h1 : ∑ a, m (A (planeBasis θ a)) ^ 2 ≤ length₁ Q A ^ 2 := by
    rw [length₁,Real.sq_sqrt (Finset.sum_nonneg fun a _ => (sq_nonneg _).trans (h _))]
    exact Finset.sum_le_sum fun a _ => h _
  rw [mul_pow]
  exact (functional_basis (planeBasis θ) (m.comp A) v).trans
    (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

theorem functional_second {Q : Form V} {m : V →L[ℝ] ℝ} (h : ∀ x, m x ^ 2 ≤ Q x x)
    (B : planeAt θ →L[ℝ] planeAt θ →L[ℝ] V) (v w : planeAt θ) :
    |m (B v w)| ≤ length₂ Q B * ‖v‖ * ‖w‖ := by
  refine abs_le_of_sq_le_sq ?_ (by unfold length₂; positivity)
  have h1 : ∑ a, ∑ c, m (B (planeBasis θ a) (planeBasis θ c)) ^ 2 ≤ length₂ Q B ^ 2 := by
    rw [length₂,Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
      (sq_nonneg _).trans (h _))]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => h _
  have h2 (c : Fin 2) : m (B v (planeBasis θ c)) ^ 2 ≤
      (∑ a, m (B (planeBasis θ a) (planeBasis θ c)) ^ 2) * ‖v‖ ^ 2 :=
    functional_basis (planeBasis θ) (m.comp (B.flip (planeBasis θ c))) v
  calc m (B v w) ^ 2 ≤ (∑ c, m (B v (planeBasis θ c)) ^ 2) * ‖w‖ ^ 2 :=
        functional_basis (planeBasis θ) (m.comp (B v)) w
    _ ≤ (∑ c, (∑ a, m (B (planeBasis θ a) (planeBasis θ c)) ^ 2) * ‖v‖ ^ 2) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun c _ => h2 c) (sq_nonneg _)
    _ = (∑ a, ∑ c, m (B (planeBasis θ a) (planeBasis θ c)) ^ 2) * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [← Finset.sum_mul,Finset.sum_comm]
    _ ≤ length₂ Q B ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by gcongr
    _ = _ := by rw [mul_pow,mul_pow]

end Functionals

/-! ### Components in the slice frame -/

section Components

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) {p : ℝ × Space} {θ : Sphere}

/-- The component of a slice vector in the direction `E_i`. -/
def coord (p : ℝ × Space) (i : Fin 3) : Space →L[ℝ] ℝ :=
  (D.slab.slice p).flip (D.frame.E i p)

theorem components_coord (p : ℝ × Space) (v : Space) (i : Fin 3) :
    D.components p v i = coord D p i v := rfl

theorem components_smul (p : ℝ × Space) (c : ℝ) (v : Space) :
    D.components p (c • v) = c • D.components p v :=
  PiLp.ext fun i => (coord D p i).map_smul c v

theorem components_sub (p : ℝ × Space) (v v' : Space) :
    D.components p (v - v') = D.components p v - D.components p v' :=
  PiLp.ext fun i => (coord D p i).map_sub v v'

theorem coord_sum (hp : p ∈ region S) (v : Space) :
    ∑ i, coord D p i v ^ 2 = D.slab.slice p v v := by
  rw [← D.length_sq hp.1 v,← D.components_norm hp.1 v,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  rfl

theorem coord_sq (hp : p ∈ region S) (i : Fin 3) (v : Space) :
    coord D p i v ^ 2 ≤ D.slab.slice p v v := by
  rw [← coord_sum D hp v]
  exact Finset.single_le_sum (f := fun i => coord D p i v ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem coord_le (hp : p ∈ region S) (i : Fin 3) (v : Space) :
    |coord D p i v| ≤ D.slab.length p v := by
  refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [D.length_sq hp.1 v]
  exact coord_sq D hp i v

/-- The map `J_ν` is bounded by H from the Euclidean length to the slice length. -/
theorem jacobian_length (hp : p ∈ region S) (v : Space) :
    D.slab.length p (D.J D.ν p v) ≤ q.H * ‖v‖ := by
  have hH := (FixedInput.H_pos q).le
  have h2 : ∑ a, D.slab.slice p (D.J D.ν p (axis a)) (D.J D.ν p (axis a)) ≤ q.H^2 :=
    (Real.sqrt_le_left hH).mp (D.J_le D.ν p.1 hp.1 p.2)
  have h3 (i : Fin 3) := functional_basis (EuclideanSpace.basisFun (Fin 3) ℝ)
    ((coord D p i).comp (D.J D.ν p)) v
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [D.length_sq hp.1,← coord_sum D hp,mul_pow]
  calc ∑ i, coord D p i (D.J D.ν p v) ^ 2 ≤
        ∑ i, (∑ a, coord D p i (D.J D.ν p (axis a)) ^ 2) * ‖v‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => (h3 i).trans_eq ?_
        simp only [EuclideanSpace.basisFun_apply]
        rfl
    _ = (∑ a, D.slab.slice p (D.J D.ν p (axis a)) (D.J D.ν p (axis a))) * ‖v‖ ^ 2 := by
        rw [← Finset.sum_mul,Finset.sum_comm]
        simp only [coord_sum D hp]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

/-! ### The comparison vector -/

/-- The comparison `W_ω` of the scaled normal increment `w_ω`. -/
def slopes (p : ℝ × Space) (θ : Sphere) : Space :=
  if ‖p.2‖ ≤ 2*q.R then √(2^D.j) • D.J D.ν p ((θ:Space) - D.ν) else D.w p θ

/-- `√Λ δ = c_*`. -/
theorem scale_width : √(2^D.j) * D.δ = D.cs := by
  have hΛ : (0:ℝ) < 2^D.j := by positivity
  rw [D.δ_eq,Real.sqrt_eq_rpow,mul_left_comm,← Real.rpow_add hΛ]
  norm_num

theorem δ_pos : 0 < D.δ := D.spectral.δ_mem.1

theorem δ_le : D.δ ≤ D.cs := by
  have h1 : (1:ℝ) ≤ √(2^D.j) := Real.one_le_sqrt.mpr (one_le_pow₀ one_le_two)
  have h2 := scale_width D
  nlinarith [δ_pos D]

/-- Both vectors have length at most `√Λ H|ω-ν|`. -/
theorem slope_lengths (hp : p ∈ region S) (θ : Sphere) :
    ‖D.components p (D.w p θ)‖ ≤ √(2^D.j) * (q.H * ‖(θ:Space) - D.ν‖) ∧
      ‖D.components p (slopes D p θ)‖ ≤ √(2^D.j) * (q.H * ‖(θ:Space) - D.ν‖) := by
  have h1 : ‖D.components p (D.w p θ)‖ ≤ √(2^D.j) * (q.H * ‖(θ:Space) - D.ν‖) := by
    rw [D.components_norm hp.1,FixedData.w,PhaseSlab.length_smul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (D.chord p.1 hp.1 p.2 θ D.ν) (Real.sqrt_nonneg _)
  refine ⟨h1,?_⟩
  by_cases h : ‖p.2‖ ≤ 2*q.R
  · rw [slopes,if_pos h,D.components_norm hp.1,PhaseSlab.length_smul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (jacobian_length D hp _) (Real.sqrt_nonneg _)
  · rw [slopes,if_neg h]
    exact h1

/-- On the cap both vectors have length at most `Hc_*`. -/
theorem slope_cap (hp : p ∈ region S) (hθ : θ ∈ D.cap) :
    ‖D.components p (D.w p θ)‖ ≤ q.H * D.cs ∧ ‖D.components p (slopes D p θ)‖ ≤ q.H * D.cs := by
  have hH := (FixedInput.H_pos q).le
  have h1 : √(2^D.j) * (q.H * ‖(θ:Space) - D.ν‖) ≤ q.H * D.cs := by
    rw [← scale_width D,mul_left_comm]
    have h2 := D.mem_cap.mp hθ
    gcongr
  exact ⟨(slope_lengths D hp θ).1.trans h1,(slope_lengths D hp θ).2.trans h1⟩

/-- The squared norm of a multiple, without measurability. -/
theorem norm_multiple {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : X → ℝ≥0∞) : eLpNorm (fun x => c * f x) 2 μ ≤ c * eLpNorm f 2 μ := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).mp ?_
  rw [mul_pow,lintegral_sq,lintegral_sq,← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)]
  simp only [mul_pow,le_refl]

theorem secNorm_multiple {F F' : ℝ × Space → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ p ∈ region S, F p ≤ c * F' p) :
    D.toOpticalSlab.secNorm 2 θ F ≤ c * D.toOpticalSlab.secNorm 2 θ F' := by
  refine (secNorm_mono D h).trans (PhaseSlab.OpticalSlab.secNorm_le fun t ht v => ?_)
  exact (norm_multiple hc fun x => F' (t,x)).trans
    (mul_le_mul_right (PhaseSlab.OpticalSlab.section_le_secNorm (Q := D.toOpticalSlab)
      (p := 2) (θ := θ) (F := F') ht v) _)

theorem sectionNorm_multiple {F F' : ℝ × Space → Sphere → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ p ∈ region S, ∀ θ ∈ D.cap, F p θ ≤ c * F' p θ) :
    D.sectionNorm F ≤ c * D.sectionNorm F' := by
  refine iSup₂_le fun θ hθ => ?_
  exact (secNorm_multiple D hc fun p hp => h p hp θ hθ).trans
    (mul_le_mul_right (secNorm_le_sectionNorm D (F := F') hθ) _)

/-- The difference of the two vectors is of second order on the own sections. -/
theorem slope_error : D.sectionNorm (fun p θ =>
    ‖D.components p (D.w p θ) - D.components p (slopes D p θ)‖ₑ) ≤
      ENNReal.ofReal (q.H * η * (D.cs * D.δ)) := by
  have hη := D.η_mem.1.le
  have hH := (FixedInput.H_pos q).le
  refine iSup₂_le fun θ hθ => ?_
  have h1 := D.linearized θ D.ν D.δ (δ_pos D) (D.mem_cap.mp hθ) ((δ_le D).trans D.cs_le.2.1)
  refine (secNorm_multiple D (c := ENNReal.ofReal √(2^D.j)) ENNReal.ofReal_ne_top
    (F' := (innerRegion S q.R).indicator fun p => ENNReal.ofReal (D.slab.length p
      (D.N p θ - D.N p D.ν - D.J D.ν p ((θ:Space) - D.ν)))) fun p hp => ?_).trans ?_
  · beta_reduce
    by_cases h : ‖p.2‖ ≤ 2*q.R
    · have h2 : p ∈ innerRegion S q.R := ⟨hp.1,mem_closedBall_zero_iff.mpr h⟩
      have h3 : D.w p θ - slopes D p θ =
          √(2^D.j) • (D.N p θ - D.N p D.ν - D.J D.ν p ((θ:Space) - D.ν)) := by
        rw [slopes,if_pos h,FixedData.w,← smul_sub]
      rw [indicator_of_mem h2,← components_sub,h3,← ofReal_norm,D.components_norm hp.1,
        PhaseSlab.length_smul,abs_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    · rw [slopes,if_neg h,sub_self,enorm_zero]
      exact zero_le
  · refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← scale_width D]
    congr 1
    ring

/-! ### Jets of the components -/

/-- Every component of W is `√Λ` times a smooth function of the angle with the bounds H. -/
theorem slope_function (hp : p ∈ region S) (i : Fin 3) : ∃ F : Sphere → ℝ,
    (∀ θ, D.components p (slopes D p θ) i = √(2^D.j) * F θ) ∧ ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ F ∧
      (∀ θ, |F θ| ≤ q.H * ‖(θ:Space) - D.ν‖) ∧ (∀ θ, ‖angularD F θ‖ ≤ q.H) ∧
        ∀ θ, ‖roundH F θ‖ ≤ q.H := by
  have hH := (FixedInput.H_pos q).le
  have hm := coord_sq D hp i
  by_cases h : ‖p.2‖ ≤ 2*q.R
  · let m : Space →L[ℝ] ℝ := (coord D p i).comp (D.J D.ν p)
    have h1 (v : Space) : |m v| ≤ q.H * ‖v‖ :=
      (coord_le D hp i _).trans (jacobian_length D hp v)
    have hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ fun θ : Sphere => m θ :=
      m.contMDiff.comp PhaseSlab.position_smooth
    refine ⟨fun θ => m θ - m D.ν,fun θ => ?_,hs.sub contMDiff_const,fun θ => ?_,fun θ => ?_,
      fun θ => ?_⟩
    · rw [slopes,if_pos h,components_smul]
      change √(2^D.j) * m ((θ:Space) - D.ν) = _
      rw [map_sub]
    · beta_reduce
      rw [← map_sub]
      exact h1 _
    · refine ContinuousLinearMap.opNorm_le_bound _ hH fun v => ?_
      rw [PhaseSlab.angularD_sub_const ((hs θ).mdifferentiableAt (by simp)),
        PhaseSlab.angularD_clm m (PhaseSlab.position_smooth θ),PhaseSlab.angularD_position]
      exact h1 _
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ hH fun v w => ?_
      rw [PhaseSlab.roundH_sub_const,PhaseSlab.roundH_clm m (PhaseSlab.position_smooth θ),
        PhaseSlab.roundH_position,map_neg,map_smul,norm_neg,smul_eq_mul,norm_mul]
      have h2 : |m (θ:Space)| ≤ q.H := (h1 _).trans_eq (by rw [norm_eq_of_mem_sphere,mul_one])
      calc ‖(⟪v,w⟫ : ℝ)‖ * ‖m (θ:Space)‖ ≤ (‖v‖ * ‖w‖) * q.H :=
            mul_le_mul (norm_inner_le_norm v w) h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
  · have hN (θ : Sphere) := PhaseSlab.normal_smooth D.phase (p := p) hp.1 (mem_univ θ)
    have hs : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ fun θ : Sphere => coord D p i (D.N p θ) := fun θ =>
      (coord D p i).contMDiff.contMDiffAt.comp θ (hN θ)
    refine ⟨fun θ => coord D p i (D.N p θ) - coord D p i (D.N p D.ν),fun θ => ?_,
      hs.sub contMDiff_const,fun θ => ?_,fun θ => ?_,fun θ => ?_⟩
    · rw [slopes,if_neg h,FixedData.w,components_smul]
      change √(2^D.j) * coord D p i (D.N p θ - D.N p D.ν) = _
      rw [map_sub]
    · beta_reduce
      rw [← map_sub]
      exact (coord_le D hp i _).trans (D.chord p.1 hp.1 p.2 θ D.ν)
    · obtain ⟨-,h4,-⟩ := D.outside p.1 hp.1 p.2 (not_le.mp h) θ
      refine ContinuousLinearMap.opNorm_le_bound _ hH fun v => ?_
      rw [PhaseSlab.angularD_sub_const ((hs θ).mdifferentiableAt (by simp)),
        PhaseSlab.angularD_clm (coord D p i) (hN θ)]
      exact (functional_first hm (normalD D.phase p θ) v).trans
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
    · obtain ⟨-,-,h4⟩ := D.outside p.1 hp.1 p.2 (not_le.mp h) θ
      refine ContinuousLinearMap.opNorm_le_bound₂ _ hH fun v w => ?_
      rw [PhaseSlab.roundH_sub_const,PhaseSlab.roundH_clm (coord D p i) (hN θ)]
      refine (functional_second hm (normalH D.phase p θ) v w).trans ?_
      gcongr

/-- The order of a smooth function on the sphere in the disk. -/
def jetConst : ℝ := sphere_jet.choose

theorem one_le_jetConst : 1 ≤ jetConst := sphere_jet.choose_spec.1

/-- The components of W have a universal order and the size `2Hc_*` in the disk of radius `2δ`. -/
theorem slope_jet (b : Frame D.ν) (hp : p ∈ region S) (i : Fin 3) :
    Nonempty (DiskJet jetConst (2*(q.H*D.cs)) fun z =>
      ((D.components p (slopes D p (chart b ((2*D.δ) • z))) i : ℝ) : ℂ)) := by
  have hH := (FixedInput.H_pos q).le
  have hδ := δ_pos D
  obtain ⟨F,h1,h2,h3,h4,h5⟩ := slope_function D hp i
  have h6 : 2*D.δ ≤ 1 := by linarith [δ_le D,D.cs_le.1]
  obtain ⟨d⟩ := sphere_jet.choose_spec.2 b h2 (h := 2*D.δ) (s := q.H) (m := jetConst)
    (B := q.H*(2*D.δ)) (by positivity) h6 one_le_jetConst
    (fun θ hθ => (h3 θ).trans (mul_le_mul_of_nonneg_left hθ hH)) h4 h5
    (le_of_eq (by rw [jetConst]; ring))
  have h7 := (DiskJet.const (m := 0) (c := ((√(2^D.j) : ℝ) : ℂ)) (B := √(2^D.j))
    (by rw [Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]) le_rfl).mul d
  have h8 : √(2^D.j) * (q.H*(2*D.δ)) = 2*(q.H*D.cs) := by
    rw [← scale_width D]
    ring
  rw [zero_add,h8] at h7
  refine ⟨h7.congr (funext fun z => ?_)⟩
  rw [h1,Complex.ofReal_mul]

end Components

end Curvature.Optical.CapProducts
