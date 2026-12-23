import Curvature.Optical.NormalizedPhase.Manifold.Metric
import Curvature.ProductSlab.Slices

/-!
# Product metrics on a slab with time faces

A metric `-n² dt² + h` on `J × ℝ³` whose coefficients have smooth extensions across the time
faces. The inclusion of the manifold `J × ℝ³` in `ℝ × ℝ³` pulls it back to a Lorentz metric, for
which the time function has lapse n and future unit normal `n⁻¹∂_t`. No uniform bound of the
coefficients is needed.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature

open Angular (Space)
open Chart (Form Lin)
open Optical
open Optical.NormalData (Event)
open Optical.NormalizedPhase
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "𝓔" => 𝓘(ℝ,Event)

/-- The coefficients of a metric `-n² dt² + h` on the closed slab `J × ℝ³`, smooth up to the
time faces. -/
structure SlabMetric (J : Time.Domain) where
  n : Event → ℝ
  h : Event → Form Space
  smooth_n : Slab.Smooth J.carrier n
  smooth_h : Slab.Smooth J.carrier h
  n_pos : ∀ {p}, p ∈ Slab.side J.carrier Space → 0 < n p
  h_symm : ∀ {p}, p ∈ Slab.side J.carrier Space → ∀ v w, h p v w = h p w v
  h_pos : ∀ {p}, p ∈ Slab.side J.carrier Space → ∀ v, v ≠ 0 → 0 < h p v v

namespace SlabMetric

variable {J : Time.Domain} (P : SlabMetric J)

/-- The set of points of the slab. -/
abbrev slab (_ : SlabMetric J) : Set Event := Slab.side J.carrier Space

/-- The spacetime metric `-n²dt² + h`. -/
def metric (p : Event) : Form Event := ClosedData.productForm (P.n p) (P.h p)

/-- The future unit normal `n⁻¹∂_t`. -/
def T (p : Event) : Event := ((P.n p)⁻¹,0)

/-- The connection coefficients, by the Koszul formula within the slab. -/
def Γ (p : Event) : Lin Event (Lin Event Event) :=
  (ContinuousLinearMap.compL ℝ Event (Lin Event ℝ) Event (P.metric p).inverse).comp
    (Chart.koszul (fderivWithin ℝ P.metric P.slab p))

/-- The covariant derivative `X ↦ D_X Y` of the spacetime metric at p. -/
def cov (Y : Event → Event) (p : Event) : Lin Event Event :=
  fderivWithin ℝ Y P.slab p + (P.Γ p).flip (Y p)

theorem metric_apply (p u v : Event) :
    P.metric p u v = -(P.n p)^2 * u.1 * v.1 + P.h p u.2 v.2 :=
  ClosedData.productForm_apply _ _ _ _

theorem cov_apply (Y : Event → Event) (p X : Event) :
    P.cov Y p X = fderivWithin ℝ Y P.slab p X + P.Γ p X (Y p) := rfl

theorem unique : UniqueDiffOn ℝ P.slab := by
  refine Slab.unique J.connected ?_
  obtain ⟨a,ha,b,hb,h⟩ := J.proper
  exact ⟨a,ha,b,hb,h.ne⟩

variable {p : Event} (hp : p ∈ P.slab)
include hp

theorem metric_symm (u v : Event) : P.metric p u v = P.metric p v u := by
  rw [metric_apply,metric_apply,P.h_symm hp u.2]
  ring

theorem metric_invertible : (P.metric p).IsInvertible :=
  ClosedData.productForm_invertible (P.n_pos hp) (P.h_pos hp)

theorem T_pair (X : Event) : P.metric p (P.T p) X = -(P.n p * X.1) := by
  have hn := (P.n_pos hp).ne'
  rw [metric_apply,T,map_zero,zero_apply,add_zero]
  field_simp

theorem T_unit : P.metric p (P.T p) (P.T p) = -1 := by
  rw [P.T_pair hp,T,mul_inv_cancel₀ (P.n_pos hp).ne']

omit hp

theorem smooth_metric_ext : Slab.Smooth J.carrier P.metric :=
  smooth_postcomp (f := fun p => (P.n p,P.h p))
    (a := fun z : ℝ × Form Space => ClosedData.productForm z.1 z.2)
    (smooth_pair P.smooth_n P.smooth_h) isOpen_univ (fun _ _ => mem_univ _)
    contDiff_productForm.contDiffOn

/-- The spacetime metric on the product manifold. -/
def field : BilinearField A (J × Space) :=
  inducedField A 𝓔 incl (fun p : Event => P.metric p)

variable {P} {q : J × Space}

theorem field_apply (u v : TangentSpace A q) :
    P.field q u v = P.metric (incl q) (dι q u) (dι q v) := rfl

theorem field_chart {a : J × Space} (hq : q ∈ (extChartAt A a).source) (u v : Event) :
    chartMetric A P.field a (extChartAt A a q) u v =
      P.metric (bwd a (extChartAt A a q)) (fderiv ℝ (bwd a) (extChartAt A a q) u)
        (fderiv ℝ (bwd a) (extChartAt A a q) v) := by
  have hi := chartD_invertible A hq
  obtain ⟨x,rfl⟩ := hi.surjective u
  obtain ⟨y,rfl⟩ := hi.surjective v
  rw [chartMetric_map A P.field hq,field_apply,bwd_chart hq,incl_deriv hq]
  rfl

theorem field_entries {a : J × Space} (hq : q ∈ (extChartAt A a).source) {ι : Type*}
    (b : Basis ι ℝ Event) : HasSmoothEntriesAt A b P.field a q := by
  intro i j
  obtain ⟨f,U,ho,hu,hf,he⟩ := extension P.smooth_metric_ext hq
  have hc := (bwd_smooth a).contDiffOn (s := bwd a ⁻¹' U)
  have hd (v : Event) : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (bwd a) y v) (bwd a ⁻¹' U) :=
    ((bwd_smooth a).fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply contDiffOn_const
  refine ⟨bwd a ⁻¹' U,fun y => f (bwd a y) (fderiv ℝ (bwd a) y (b i)) (fderiv ℝ (bwd a) y (b j)),
    ho.preimage (bwd_smooth a).continuous,hu,
    ((hf.comp hc fun _ h => h).clm_apply (hd _)).clm_apply (hd _),?_⟩
  rintro y ⟨hy,hU⟩
  obtain ⟨z,hz,rfl⟩ := (extChartAt A a).surjOn hy
  dsimp only
  rw [field_chart hz,he ⟨?_,hU⟩]
  rw [bwd_chart hz]
  exact incl_mem z

theorem field_frame (q : J × Space) :
    ∃ b : Basis (Fin (1+3)) ℝ (TangentSpace A q),
      Observer.LorentzFrame (P.field q).toBilinForm b 0 := by
  have hq := incl_mem q
  obtain ⟨b,hb⟩ := product_frame (P.n_pos hq) (P.h_symm hq) (P.h_pos hq)
  obtain ⟨e,he⟩ := incl_invertible q
  refine ⟨b.map e.symm.toLinearEquiv,fun i j => ?_⟩
  rw [← hb i j]
  change P.metric (incl q) (dι q (e.symm (b i))) (dι q (e.symm (b j))) = P.metric (incl q) _ _
  rw [← he]
  exact congrArg₂ (fun u v => P.metric (incl q) u v) (e.apply_symm_apply _) (e.apply_symm_apply _)

variable (P) in
theorem lorentzian : IsLorentzian A P.field := by
  have hd : finrank ℝ Event = 1+3 := by
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin]
  refine ⟨⟨fun q u v => P.metric_symm (incl_mem q) _ _,fun q u v huv => ?_,
    fun q a hq => field_entries hq _⟩,by rw [hd]; norm_num,fun q => ?_⟩
  · apply (incl_invertible q).injective
    apply (P.metric_invertible (incl_mem q)).injective
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w,rfl⟩ := (incl_invertible q).surjective w
    exact DFunLike.congr_fun huv w
  · obtain ⟨b,hb⟩ := P.field_frame q
    refine ⟨b.reindex (finCongr hd.symm),fun i j => ?_⟩
    have h0 : (finCongr hd.symm).symm i = 0 ↔ i = ⟨0,by rw [hd]; norm_num⟩ :=
      Equiv.symm_apply_eq _
    rw [Basis.reindex_apply,Basis.reindex_apply,hb]
    simp only [EmbeddingLike.apply_eq_iff_eq,h0]

section Clock

variable {F : Event → ℝ}

theorem restrict_deriv (hF : DifferentiableWithinAt ℝ F P.slab (incl q)) (v : TangentSpace A q) :
    mvfderiv A (F ∘ incl) q v = fderivWithin ℝ F P.slab (incl q) (dι q v) :=
  DFunLike.congr_fun (has_deriv hF).mfderiv v

/-- The gradient of a restriction, in the coordinates of the slab. -/
theorem restrict_gradient (hF : DifferentiableWithinAt ℝ F P.slab (incl q)) {Z : Event}
    (hZ : ∀ X, P.metric (incl q) Z X = fderivWithin ℝ F P.slab (incl q) X) :
    dι q (gradient A P.field (F ∘ incl) q) = Z := by
  apply (P.metric_invertible (incl_mem q)).injective
  refine ContinuousLinearMap.ext fun X => ?_
  obtain ⟨v,rfl⟩ := (incl_invertible q).surjective X
  rw [hZ,← restrict_deriv hF]
  exact P.lorentzian.toSmoothMetric.gradient_pairing _ _ _

variable (P) in
theorem clock_gradient (q : J × Space) :
    dι q (gradient A P.field (cutClock J) q) = -(P.n (incl q))⁻¹ • P.T (incl q) := by
  refine restrict_gradient (F := Prod.fst) differentiableWithinAt_fst fun X => ?_
  have hn := (P.n_pos (incl_mem q)).ne'
  rw [map_smul,smul_apply,smul_eq_mul,P.T_pair (incl_mem q),
    fderivWithin_fst (P.unique _ (incl_mem q))]
  change _ = X.1
  field_simp

variable (P) in
theorem clock_square (q : J × Space) :
    clockSquare A P.field (cutClock J) q = -((P.n (incl q))⁻¹)^2 := by
  rw [clockSquare,field_apply,clock_gradient,map_smul,map_smul,smul_apply,P.T_unit (incl_mem q)]
  simp only [smul_eq_mul]
  ring

variable (P) in
theorem timelike (q : J × Space) : clockSquare A P.field (cutClock J) q < 0 := by
  rw [clock_square]
  exact neg_neg_of_pos (pow_pos (inv_pos.mpr (P.n_pos (incl_mem q))) 2)

variable (P) in
/-- The lapse of the time function is n. -/
theorem lapse_eq (q : J × Space) : Curvature.lapse A P.field (cutClock J) q = P.n (incl q) := by
  rw [Curvature.lapse,clock_square,neg_neg,
    Real.sqrt_sq (inv_pos.mpr (P.n_pos (incl_mem q))).le,inv_inv]

variable (P) in
/-- The unit normal of the time function is `n⁻¹∂_t`. -/
theorem normal_eq (q : J × Space) :
    dι q (normal A P.field (cutClock J) q) = P.T (incl q) := by
  have hn := (P.n_pos (incl_mem q)).ne'
  rw [normal,map_smul,clock_gradient,lapse_eq,smul_smul,neg_mul_neg,mul_inv_cancel₀ hn,one_smul]

variable (P) in
/-- The slab with the slices `{r} × ℝ³`. -/
theorem temporal : Coarea.TemporalSlab (V := Space) A P.field J (cutClock J)
    (fun _ => Space) slice := ProductSlab.product_temporal P.lorentzian P.timelike

end Clock
end SlabMetric
end Curvature
