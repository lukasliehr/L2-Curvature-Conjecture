import Curvature.Dispersive.Rays.Generators

/-!
# Two-point data, alignment and critical directions

Lemma `st:dispersive:wavefront-lemma` and Definitions `st:curved:alignment` and
`st:dispersive:two-point`. For a point `x` of an earlier slice and a point `y` of a later one the
phase difference is a smooth function on the sphere. It has a maximizing direction, and the
integral of the lapse along the corresponding ray is positive.
-/

open Set Module Manifold MeasureTheory
open scoped Manifold Topology ContDiff RealInnerProductSpace
noncomputable section

namespace Curvature.Dispersive

open Angular (Sphere Space planeAt)
open Coarea (vectorLength)

section Critical

variable {F : Sphere → ℝ} {θ : Sphere} (hm : ∀ ν, F ν ≤ F θ)
include hm

/-- At a maximum of a function on the sphere every local representation by any map of a plane set
into the sphere is stationary. -/
theorem critical_local {V : Set (EuclideanSpace ℝ (Fin 2))} (hV : IsOpen V)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ V) (Q : V → Sphere) (hQ : Q ⟨a,ha⟩ = θ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ v : V, f v = F (Q v))
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hA : HasFDerivAt f A a) : A = 0 := by
  refine IsLocalMax.hasFDerivAt_eq_zero (f := f) (a := a) ?_ hA
  filter_upwards [hV.mem_nhds ha] with v hv
  rw [hf ⟨v,hv⟩,hf ⟨a,ha⟩,hQ]
  exact hm _

/-- The angular differential vanishes at a maximum. -/
theorem critical (hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) F θ) :
    mfderiv (𝓡 2) 𝓘(ℝ,ℝ) F θ = 0 ∧ angularD F θ = 0 := by
  have h (v : planeAt θ) : angularD F θ v = 0 := by
    refine IsLocalMax.hasDerivAt_eq_zero (f := fun s => F (line θ v s)) ?_ (line_deriv hd v)
    filter_upwards with s
    rw [line_zero]
    exact hm _
  exact ⟨ContinuousLinearMap.ext fun v => (angularD_apply F θ v).symm.trans (h _),
    ContinuousLinearMap.ext h⟩

end Critical

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} {o : DivCurl.TimeOrientation I g} {u : M × Sphere → ℝ}

section Length

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E]

/-- The operator norm of a map from an angular plane, with the Euclidean norm in the domain and
the length of `g` in the target. -/
def angularLength (g : BilinearField I M) {p : M} {θ : Sphere}
    (A : planeAt θ →L[ℝ] TangentSpace I p) : ℝ :=
  ⨆ v : Metric.closedBall (0 : planeAt θ) 1, vectorLength g (A v)

theorem vectorLength_nonneg {p : M} (X : TangentSpace I p) : 0 ≤ vectorLength g X :=
  Real.sqrt_nonneg _

theorem vectorLength_smul {p : M} (c : ℝ) (X : TangentSpace I p) :
    vectorLength g (c • X) = |c| * vectorLength g X := by
  rw [vectorLength,vectorLength,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg c),Real.sqrt_mul_self_eq_abs]

variable {p : M} {θ : Sphere} (A : planeAt θ →L[ℝ] TangentSpace I p)

theorem angularLength_bounded :
    BddAbove (range fun v : Metric.closedBall (0 : planeAt θ) 1 => vectorLength g (A v)) := by
  haveI : CompactSpace (Metric.closedBall (0 : planeAt θ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine (isCompact_range (Real.continuous_sqrt.comp ?_)).bddAbove
  let B : E →L[ℝ] E →L[ℝ] ℝ := g p
  let A' : planeAt θ →L[ℝ] E := A
  have h : Continuous fun v : planeAt θ => B (A' v) (A' v) :=
    (B.continuous.comp A'.continuous).clm_apply A'.continuous
  exact h.comp continuous_subtype_val

theorem angularLength_nonneg : 0 ≤ angularLength g A :=
  Real.iSup_nonneg fun _ => vectorLength_nonneg _

/-- The operator bound on every vector. -/
theorem le_angularLength (v : planeAt θ) : vectorLength g (A v) ≤ angularLength g A * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero,norm_zero,mul_zero,vectorLength,map_zero,Real.sqrt_zero]
  have hn := norm_pos_iff.mpr hv
  have h := le_ciSup (angularLength_bounded (g := g) A) ⟨‖v‖⁻¹ • v,by
    rw [mem_closedBall_zero_iff,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne']⟩
  simp only [map_smul,vectorLength_smul,abs_inv,abs_norm] at h
  rwa [inv_mul_le_iff₀ hn,mul_comm] at h

/-- Every operator bound is above the norm. -/
theorem angularLength_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : planeAt θ, vectorLength g (A v) ≤ c * ‖v‖) : angularLength g A ≤ c := by
  haveI : Nonempty (Metric.closedBall (0 : planeAt θ) 1) :=
    ⟨⟨0,Metric.mem_closedBall_self zero_le_one⟩⟩
  exact ciSup_le fun v => (h v).trans
    (mul_le_of_le_one_right hc (mem_closedBall_zero_iff.mp v.property))

end Length

/-- Definition `st:curved:alignment`. The phase family is `δ`-aligned on the times `K` if at every
point one linear isometry of the Euclidean space onto the tangent space of the slice approximates
all normals and their angular differentials. The isometry may depend on the point in any way. -/
structure Aligned (h : PhaseFamily (V := V) I g J t P j o u) (K : Set ℝ) (δ : ℝ) : Prop where
  interval : K.OrdConnected
  subset : K ⊆ J.carrier
  pos : 0 < δ
  small : δ ≤ 1/10
  isometry : ∀ p, t p ∈ K → ∃ Q : Space →L[ℝ] TangentSpace I p,
    (∀ x, mvfderiv I t p (Q x) = 0) ∧ (∀ x y, g p (Q x) (Q y) = ⟪x,y⟫) ∧
    ∀ θ : Sphere, vectorLength g (h.N p θ - Q θ.val) +
      angularLength g (h.dN p θ - Q.comp (planeAt θ).subtypeL) ≤ δ

theorem Aligned.mono {h : PhaseFamily (V := V) I g J t P j o u} {K K' : Set ℝ} {δ δ' : ℝ}
    (A : Aligned h K δ) (hc : K'.OrdConnected) (hs : K' ⊆ K) (hd : δ ≤ δ') (hd' : δ' ≤ 1/10) :
    Aligned h K' δ' :=
  ⟨hc,hs.trans A.subset,A.pos.trans_le hd,hd',fun p hp => by
    obtain ⟨Q,h₁,h₂,h₃⟩ := A.isometry p (hs hp)
    exact ⟨Q,h₁,h₂,fun θ => (h₃ θ).trans hd⟩⟩

/-- The condition is vacuous on the empty interval. -/
theorem aligned_empty (h : PhaseFamily (V := V) I g J t P j o u) {δ : ℝ} (hδ : 0 < δ)
    (hd : δ ≤ 1/10) : Aligned h ∅ δ :=
  ⟨ordConnected_empty,empty_subset _,hδ,hd,fun _ hp => hp.elim⟩

/-- Definition `st:dispersive:two-point`: two times with (D5) on the interval between them and a
point of the earlier slice. -/
structure TwoPoint (h : PhaseFamily (V := V) I g J t P j o u) where
  start : J
  stop : J
  lt : start.val < stop.val
  charts : h.D5 (Icc start.val stop.val)
  x : P start

namespace TwoPoint

variable {h : PhaseFamily (V := V) I g J t P j o u} (D : TwoPoint h)

/-- The time distance. -/
def R : ℝ := D.stop.val - D.start.val

theorem R_pos : 0 < D.R := sub_pos.mpr D.lt

theorem rays : Rays.Interval h (Icc D.start.val D.stop.val) :=
  ⟨ordConnected_Icc,J.connected.out D.start.property D.stop.property,D.charts⟩

def first : Icc D.start.val D.stop.val := ⟨D.start.val,left_mem_Icc.mpr D.lt.le⟩

def last : Icc D.start.val D.stop.val := ⟨D.stop.val,right_mem_Icc.mpr D.lt.le⟩

/-- The ray from `x` as an ambient curve. -/
def ray (θ : Sphere) : ℝ → M := D.rays.curve D.first D.x θ

/-- The endpoint of the ray in the later slice. -/
def z (θ : Sphere) : P D.stop := D.rays.ζ D.first D.x θ D.last

/-- The phase difference. -/
def G (y : P D.stop) (θ : Sphere) : ℝ := u (j D.stop y,θ) - u (j D.start D.x,θ)

/-- The maximum of the phase difference. -/
def m (y : P D.stop) : ℝ := ⨆ θ, D.G y θ

/-- The area of a sublevel of the absolute phase difference. -/
def area (y : P D.stop) (r : ℝ) : ℝ := Angular.σ.real {θ | |D.G y θ| ≤ r}

/-- The integral of the lapse along the ray. -/
def ℓ (θ : Sphere) : ℝ := ∫ τ in D.start.val..D.stop.val, h.n (D.ray θ τ)

/-- The maximizing directions of `y`. -/
def Maximizing (y : P D.stop) (θ : Sphere) : Prop := D.G y θ = D.m y

variable (y : P D.stop)

theorem G_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (D.G y) :=
  (h.angle_smooth (j D.stop y)).sub (h.angle_smooth (j D.start D.x))

/-- The sublevels are closed. -/
theorem sublevel_closed (r : ℝ) : IsClosed {θ | |D.G y θ| ≤ r} :=
  isClosed_le (D.G_smooth y).continuous.abs continuous_const

theorem G_bounded : BddAbove (range (D.G y)) :=
  (isCompact_range (D.G_smooth y).continuous).bddAbove

theorem le_m (θ : Sphere) : D.G y θ ≤ D.m y := le_ciSup (D.G_bounded y) θ

theorem Maximizing.le {D : TwoPoint h} {y : P D.stop} {θ : Sphere} (hθ : D.Maximizing y θ)
    (ν : Sphere) : D.G y ν ≤ D.G y θ := (D.le_m y ν).trans_eq hθ.symm

/-- The maximum is attained. -/
theorem exists_maximizing : ∃ θ, D.Maximizing y θ := by
  haveI : Nonempty Sphere := ⟨⟨EuclideanSpace.single 0 1,by simp⟩⟩
  obtain ⟨θ,-,hθ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (D.G_smooth y).continuous.continuousOn
  exact ⟨θ,le_antisymm (D.le_m y θ) (ciSup_le fun ν => hθ (mem_univ ν))⟩

variable [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] (θ : Sphere)

/-- The lapse is continuous along the ray, the endpoints included. -/
theorem lapse_ray : ContinuousOn (fun τ => h.n (D.ray θ τ)) (Icc D.start.val D.stop.val) :=
  h.lapse_continuous.comp_continuousOn (D.rays.curve_smooth D.first D.x θ).continuousOn

theorem lapse_integrable : IntervalIntegrable (fun τ => h.n (D.ray θ τ)) volume
    D.start.val D.stop.val := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le D.lt.le]
  exact D.lapse_ray θ

/-- The lapse integral is positive. -/
theorem ℓ_pos : 0 < D.ℓ θ :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (D.lapse_integrable θ)
    (fun _ _ => h.lapse_pos _) D.lt

end TwoPoint

end Curvature.Dispersive
