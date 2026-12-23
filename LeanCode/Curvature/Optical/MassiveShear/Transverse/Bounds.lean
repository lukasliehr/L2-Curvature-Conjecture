import Curvature.Optical.MassiveShear.Incoming
import Curvature.Optical.MassiveShear.Transverse.Fields
import Curvature.Optical.MassiveShear.Transverse.Sections
import Curvature.Optical.PhaseSlab.SliceGradient

/-!
# Norms of the coefficients on a cut

For `st:fd116-2:transverse`. All norms are for `dy` in the transported chart of a cut. The sum `q`
of the sizes of `χ, k_P, ζ, κ, d` is small in `L⁴`, `Zτ` is small in `L²` by the trace of the
Riccati equation and the time maximum of `Bτ`, and the differential of the lapse `b` is small in
`L²`. The commutator tensor is `±r_Z(e_j)` up to `4Kq²`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Angular (Sphere Space)
open Heat.Parameter (Time)
open PhaseSlab (tau joint_b joint_slab)
open Sharp (X)
open Sharp.Frame (Word)

namespace Transverse

/-- A continuous function on the chart with a bound of its `L^p` norm for `dy`. -/
structure Sized (p : ℝ≥0∞) (f : X → ℝ) (a : ℝ) : Prop where
  continuous : Continuous f
  nonneg : 0 ≤ a
  bound : eLpNorm f p volume ≤ ENNReal.ofReal a

namespace Sized

variable {p : ℝ≥0∞} {f g : X → ℝ} {a b : ℝ}

theorem add (h : Sized p f a) (h' : Sized p g b) (hp : 1 ≤ p) :
    Sized p (fun y => f y + g y) (a+b) where
  continuous := h.continuous.add h'.continuous
  nonneg := add_nonneg h.nonneg h'.nonneg
  bound := by
    rw [ENNReal.ofReal_add h.nonneg h'.nonneg]
    exact (eLpNorm_add_le h.continuous.aestronglyMeasurable
      h'.continuous.aestronglyMeasurable hp).trans (add_le_add h.bound h'.bound)

theorem of_le (h : Sized p f a) {c : ℝ} (hc : 0 ≤ c) (hg : Continuous g)
    (hle : ∀ y, |g y| ≤ c * |f y|) : Sized p g (c*a) where
  continuous := hg
  nonneg := mul_nonneg hc h.nonneg
  bound := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := g) (g := f) (c := c)
      (.of_forall hle) p).trans ?_
    rw [ENNReal.ofReal_mul hc]
    exact mul_le_mul' le_rfl h.bound

theorem abs (h : Sized p f a) : Sized p (fun y => |f y|) a :=
  ⟨h.continuous.abs,h.nonneg,(eLpNorm_norm f).trans_le h.bound⟩

theorem mono (h : Sized p f a) (hab : a ≤ b) : Sized p f b :=
  ⟨h.continuous,h.nonneg.trans hab,h.bound.trans (ENNReal.ofReal_le_ofReal hab)⟩

theorem mul (h : Sized 4 f a) (h' : Sized 4 g b) : Sized 2 (fun y => f y * g y) (a*b) where
  continuous := h.continuous.mul h'.continuous
  nonneg := mul_nonneg h.nonneg h'.nonneg
  bound := CutTrace.product_L2 h.continuous.aestronglyMeasurable
    h'.continuous.aestronglyMeasurable h.nonneg h.bound h'.bound

end Sized

end Transverse

open Transverse (Sized)

section Screen

variable {J : Curvature.Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} {P : PositivePhase D G O}
    {p : ℝ × M} {θ : A}

/-- The incoming null field is jointly smooth. -/
theorem bar_joint : P.JointVector fun p θ => P.B p θ :=
  .of fun _ hψ => ⟨_,fun _ hθ => comp_B hψ hθ⟩

/-- The incoming derivative of the expansion is a smooth screen field of rank zero. -/
theorem expansionB_screen :
    P.ScreenField fun p θ => P.DP θ (fun q => expansionT P q θ) p (P.B p θ) :=
  expansionT_screen.DP bar_joint

variable (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)
include hp hθ

/-- The pairings of the normal maps, in the components on `T` and `N`. -/
theorem normal_pair {a : ℝ × E} (ha : P.proj p θ a = a) (X Y : ℝ × E) :
    D.metric p (normalMap P p θ (radial P θ p) X) (normalMap P p θ a Y) =
      P.b p θ * (((P.jet p θ).kappa X - (P.jet p θ).zeta X) * (P.jet p θ).theta a Y -
        (P.jet p θ).kappa X * (P.jet p θ).eta a Y) ∧
    D.metric p (normalMap P p θ a Y) (normalMap P p θ (radial P θ p) X) =
      P.b p θ * (((P.jet p θ).kappa X - (P.jet p θ).zeta X) * (P.jet p θ).theta a Y -
        (P.jet p θ).kappa X * (P.jet p θ).eta a Y) := by
  have e (x y : ℝ) : x • D.T p - y • P.N p θ = x • D.T p + (-y) • P.N p θ := by
    rw [neg_smul,sub_eq_add_neg]
  rw [normalMap_radial hp hθ,normalMap_screen hp hθ ha,e,e,metric_normal hp hθ,
    metric_normal hp hθ]
  constructor <;> ring

end Screen

namespace Geometry

variable {S : ℝ} (G : Geometry S) (θ : Sphere) (p : ℝ × Space)

/-- The sum of the sizes of `χ, k_P, ζ, κ` and `d`. -/
def opticalSize : ℝ :=
  G.mag θ (fun p => two (G.phase.jet p θ).chi) p + G.mag θ (fun p => two (G.phase.jet p θ).eta) p +
    G.mag θ (fun p => one (G.phase.jet p θ).zeta) p +
      G.mag θ (fun p => one (G.phase.jet p θ).kappa) p + |(G.phase.jet p θ).d|

theorem opticalSize_eq : G.opticalSize θ p =
    G.phase.size p θ (two (G.phase.jet p θ).chi) + G.phase.size p θ (two (G.phase.jet p θ).eta) +
      G.phase.size p θ (one (G.phase.jet p θ).zeta) +
        G.phase.size p θ (one (G.phase.jet p θ).kappa) + |(G.phase.jet p θ).d| := rfl

theorem opticalSize_nonneg : 0 ≤ G.opticalSize θ p :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (G.phase.size_nonneg _) (G.phase.size_nonneg _))
    (G.phase.size_nonneg _)) (G.phase.size_nonneg _)) (abs_nonneg _)

theorem opticalSize_parts : G.phase.size p θ (two (G.phase.jet p θ).chi) ≤ G.opticalSize θ p ∧
    |(G.phase.jet p θ).d| ≤ G.opticalSize θ p := by
  have h₁ := G.phase.size_nonneg (p := p) (θ := θ) (two (G.phase.jet p θ).chi)
  have h₂ := G.phase.size_nonneg (p := p) (θ := θ) (two (G.phase.jet p θ).eta)
  have h₃ := G.phase.size_nonneg (p := p) (θ := θ) (one (G.phase.jet p θ).zeta)
  have h₄ := G.phase.size_nonneg (p := p) (θ := θ) (one (G.phase.jet p θ).kappa)
  have h₅ := abs_nonneg (G.phase.jet p θ).d
  rw [opticalSize_eq]
  constructor <;> linarith

end Geometry

namespace Sheet

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X)

/-- A component is at most the size of the tensor. -/
theorem component_le {r : ℕ} (A : (ℝ × Space) [×r]→L[ℝ] ℝ) (w : Word r) :
    |A fun i => C.E y (w i)| ≤ G.phase.size (C.Φ y) θ A := by
  refine abs_le_of_sq_le_sq ?_ (G.phase.size_nonneg _)
  rw [C.size_frame y A]
  exact Finset.single_le_sum (f := fun w : Word r => (A fun i => C.E y (w i)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ w)

theorem component_one (a : (ℝ × Space) →L[ℝ] ℝ) (i : Fin 2) :
    |a (C.E y i)| ≤ G.phase.size (C.Φ y) θ (one a) := C.component_le y (one a) ![i]

theorem component_two (B : Curvature.Chart.Form (ℝ × Space)) (i j : Fin 2) :
    |B (C.E y i) (C.E y j)| ≤ G.phase.size (C.Φ y) θ (two B) := C.component_le y (two B) ![i,j]

/-- The frame components of the optical tensors are at most `q`. -/
theorem optical_le (i j : Fin 2) : let u := G.phase.jet (C.Φ y) θ
    |u.theta (C.E y i) (C.E y j)| ≤ G.opticalSize θ (C.Φ y) ∧
      |u.eta (C.E y i) (C.E y j)| ≤ G.opticalSize θ (C.Φ y) ∧
        |u.kappa (C.E y i)| ≤ G.opticalSize θ (C.Φ y) ∧
          |u.kappa (C.E y i) - u.zeta (C.E y i)| ≤ G.opticalSize θ (C.Φ y) := by
  intro u
  have h₁ := C.component_two y u.chi i j
  have h₂ := C.component_two y u.eta i j
  have h₃ := C.component_one y u.zeta i
  have h₄ := C.component_one y u.kappa i
  have h₅ := abs_nonneg u.d
  have h₆ := (abs_nonneg _).trans h₁
  have h₇ := (abs_nonneg _).trans h₂
  have h₈ := (abs_nonneg _).trans h₃
  have h₉ := (abs_nonneg _).trans h₄
  have e₁ : |u.theta (C.E y i) (C.E y j)| ≤ |u.chi (C.E y i) (C.E y j)| +
    |u.eta (C.E y i) (C.E y j)| := abs_add_le _ _
  have e₂ := abs_sub (u.kappa (C.E y i)) (u.zeta (C.E y i))
  rw [G.opticalSize_eq]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem mem_time : (C.Φ y).1 ∈ Icc 0 S := C.time

/-- `K_Z` in the frame. -/
theorem rate_le {K : ℝ} (hb : G.phase.b (C.Φ y) θ ∈ Icc 0 K) (i c : Fin 2) :
    |C.rate y i c| ≤ K * G.opticalSize θ (C.Φ y) := by
  have h : C.rate y i c = G.phase.b (C.Φ y) θ *
      (G.phase.jet (C.Φ y) θ).theta (C.E y i) (C.E y c) := by
    rw [C.rate_eq]
    rfl
  rw [h,abs_mul,abs_of_nonneg hb.1]
  exact mul_le_mul hb.2 (C.optical_le y i c).1 (abs_nonneg _) (hb.1.trans hb.2)

/-- The curvature part of the commutator tensor. -/
def curl (i : Fin 2) : ℝ :=
  if i = 0 then -rZ G.phase (C.Φ y) θ (C.E y 1) else rZ G.phase (C.Φ y) θ (C.E y 0)

/-- The commutator tensor is its curvature part up to a quadratic term. -/
theorem turn_le {K : ℝ} (hb : G.phase.b (C.Φ y) θ ∈ Icc 0 K) (i : Fin 2) :
    |C.turn y i 0 1 - C.curl y i| ≤ 4 * (K * G.opticalSize θ (C.Φ y) ^ 2) := by
  have hp := C.mem_time y
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hf (j : Fin 2) : G.phase.proj (C.Φ y) θ (C.E y j) = C.E y j :=
    (C.screenPair y).fix (p := C.Φ y) hp hθ j
  have h₁ := JZ_entries (P := G.phase) (p := C.Φ y) hp hθ (hf i) (hf 1) (hf 0)
  rw [(normal_pair (P := G.phase) (p := C.Φ y) hp hθ (hf i) (C.E y 1) (C.E y 0)).1,
    (normal_pair (P := G.phase) (p := C.Φ y) hp hθ (hf i) (C.E y 0) (C.E y 1)).2,
    (C.screenPair y).pair,(C.screenPair y).pair] at h₁
  rw [C.turn_eq,C.metric_symm,h₁]
  obtain ⟨a₁,a₂,a₃,a₄⟩ := C.optical_le y i 0
  obtain ⟨b₁,b₂,b₃,b₄⟩ := C.optical_le y i 1
  obtain ⟨-,-,c₃,c₄⟩ := C.optical_le y 0 0
  obtain ⟨-,-,d₃,d₄⟩ := C.optical_le y 1 0
  have hq := G.opticalSize_nonneg θ (C.Φ y)
  set q := G.opticalSize θ (C.Φ y)
  set u := G.phase.jet (C.Φ y) θ
  set b := G.phase.b (C.Φ y) θ
  have hc : rZ G.phase (C.Φ y) θ (C.E y 0) * (if (1 : Fin 2) = i then 1 else 0) -
      rZ G.phase (C.Φ y) θ (C.E y 1) * (if i = 0 then 1 else 0) = C.curl y i := by
    obtain rfl | rfl := index_cases i <;> simp [curl]
  rw [hc,add_sub_cancel_left]
  have m {x z : ℝ} (hx : |x| ≤ q) (hz : |z| ≤ q) : |x*z| ≤ q^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul hx hz (abs_nonneg _) hq
  have n (x z w : ℝ) (hx : |x| ≤ q^2) (hz : |z| ≤ q^2) : |b * (x - z)| ≤ 2*(K*q^2) := by
    rw [abs_mul,abs_of_nonneg hb.1]
    refine (mul_le_mul hb.2 ((abs_sub _ _).trans (add_le_add hx hz)) (abs_nonneg _)
      (hb.1.trans hb.2)).trans_eq ?_
    ring
  refine (abs_sub _ _).trans ((add_le_add (n _ _ 0 (m d₄ a₁) (m d₃ a₂))
    (n _ _ 0 (m c₄ b₁) (m c₃ b₂))).trans_eq ?_)
  ring

/-- The differential of a smooth function of the slab along the chart is bounded by its gradient on
the section. -/
theorem scalar_slope {f : ℝ × Space → ℝ}
    (hf : SmoothFunction (Curvature.Time.Domain.closedInterval G.pos) Space f)
    (hg : ∀ v, C.L.g y v v ≤ 2 * ‖v‖^2) : ‖fderiv ℝ (fun y => f (C.Φ y)) y‖ ≤
      2 * G.phase.size (C.Φ y) θ (one (G.phase.gradP θ f (C.Φ y))) := by
  have hp := C.mem_time y
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hs := G.phase.size_nonneg (p := C.Φ y) (θ := θ) (one (G.phase.gradP θ f (C.Φ y)))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two hs) fun v => ?_
  set Y := C.lift y v with hY
  have h₁ : G.phase.proj (C.Φ y) θ Y = Y :=
    (G.phase.plane_proj (p := C.Φ y) hp hθ).mp
      ((PositivePhase.plane_iff (p := C.Φ y) hp hθ).mpr ⟨rfl,C.level y v⟩)
  have h₂ : Y = ∑ a, G.slab.metric (C.Φ y) Y (C.E y a) • C.E y a :=
    h₁.symm.trans ((C.screenPair y).proj (p := C.Φ y) hp hθ Y)
  have h₃ : C.L.g y v v = ∑ a, G.slab.metric (C.Φ y) Y (C.E y a) ^ 2 := by
    refine (C.metric_lift y v v).symm.trans ((congrArg (G.slab.metric (C.Φ y) Y) h₂).trans ?_)
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul,smul_eq_mul,sq]
  have h₄ : fderiv ℝ (fun y => f (C.Φ y)) y v =
      ∑ a, G.slab.metric (C.Φ y) Y (C.E y a) * G.phase.gradP θ f (C.Φ y) (C.E y a) := by
    rw [C.scalar_deriv hf]
    have h₅ : NormalSlab.diff (Curvature.Time.Domain.closedInterval G.pos) f (C.Φ y) Y =
        G.phase.gradP θ f (C.Φ y) Y :=
      congrArg (NormalSlab.diff (Curvature.Time.Domain.closedInterval G.pos) f (C.Φ y)) h₁.symm
    refine h₅.trans ((congrArg (G.phase.gradP θ f (C.Φ y)) h₂).trans ?_)
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [h₄,(C.screenPair y).size_one (p := C.Φ y) hp hθ,Real.norm_eq_abs]
  have h₆ := abs_le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => G.slab.metric (C.Φ y) Y (C.E y a))
      fun a => G.phase.gradP θ f (C.Φ y) (C.E y a)).trans_eq
    (show _ = (√(∑ a, G.slab.metric (C.Φ y) Y (C.E y a) ^ 2) *
      √(∑ a, G.phase.gradP θ f (C.Φ y) (C.E y a) ^ 2)) ^ 2 by
        rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)])) (by positivity)
  refine h₆.trans ?_
  rw [← h₃]
  have h₇ : √(C.L.g y v v) ≤ 2 * ‖v‖ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,(hg v).trans ?_⟩
    nlinarith [sq_nonneg ‖v‖]
  refine (mul_le_mul_of_nonneg_right h₇ (Real.sqrt_nonneg _)).trans_eq ?_
  ring

end Sheet

namespace Face

variable {S : ℝ} {G : Geometry S} {v : ℝ} {θ : Sphere} (F : Face G v θ) {t : ℝ}

/-- Every section is bounded by the mixed norm with the maximum in time inside. -/
theorem section_two {g : ℝ × Space → ℝ} (hg : ContinuousOn (g ∘ F.Φ) (ClosedData.cylinder 0 S X))
    (ht : t ∈ Icc 0 S) : eLpNorm (fun y => g (F.Φ (t,y))) 2 volume ≤ F.rayMax g := by
  have h : F.rayMax g = eLpNorm (RaySup.maximum S (g ∘ F.Φ)) 2 volume := RaySup.xt_eq G.pos hg 2
  rw [h]
  exact eLpNorm_mono_enorm fun y =>
    (RaySup.maximum_ge ht y (g ∘ F.Φ)).trans_eq (enorm_eq_self _).symm

section Sizes

variable {K h η : ℝ} {prof : Heat.Profiles} (hb : F.Bounds K h η prof) (ht : t ∈ Icc 0 S)
include hb ht

theorem size_nonneg : 0 ≤ K*η :=
  have hs := hb.slices ⟨t,ht⟩
  mul_nonneg (zero_le_one.trans hs.one) hs.size.1

/-- A screen tensor with a sectional bound is small in `L⁴`. -/
theorem tensor_sized {r : ℕ} {A : ℝ × Space → (ℝ × Space) [×r]→L[ℝ] ℝ}
    (hA : G.phase.ScreenTensor θ A) (hB : F.sectional (G.mag θ A) ≤ ENNReal.ofReal (K*η)) :
    Sized 4 (fun y => G.mag θ A (F.Φ (t,y))) (2*(K*η)) := by
  refine ⟨?_,mul_nonneg zero_le_two (F.size_nonneg hb ht),F.scalar_four hb.slices hb.small ht hB⟩
  have e : (fun y => G.mag θ A (F.Φ (t,y))) = fun y => ‖F.comp A (t,y)‖ :=
    funext fun y => (F.norm_comp (z := (t,y)) ⟨ht,mem_univ _⟩ A).symm
  rw [e]
  exact ((contDiff_piLp 2).mpr fun w => F.section_smooth ht hA w).continuous.norm

/-- `‖q‖₄ ≤ 10Kη` on every section. -/
theorem optical_sized : Sized 4 (fun y => G.opticalSize θ (F.Φ (t,y))) (10*(K*η)) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨⟨h₁,h₂,h₃,h₄,_,h₆,_⟩,_⟩ := sum_terms hb.ordinary
  have hd : Sized 4 (fun y => (fun p => (G.phase.jet p θ).d) (F.Φ (t,y))) (2*(K*η)) :=
    ⟨F.section_continuous ht (f := fun p => (G.phase.jet p θ).d)
      ((AngularGeometry.PositivePhase.comp_d (P := G.phase) (IsManifold.chart_mem_maximalAtlas θ)
        (PositivePhase.preferred_angle hθ)).regular (PositivePhase.preferred_angle hθ)),
      mul_nonneg zero_le_two (F.size_nonneg hb ht),
        F.scalar_four hb.slices hb.small ht (f := fun p => (G.phase.jet p θ).d) h₆⟩
  have he : (1:ℝ≥0∞) ≤ 4 := by norm_num
  have e₁ := F.tensor_sized hb ht (screen_tensor (chi_screen G.phase) hθ) h₁
  have e₂ := F.tensor_sized hb ht (screen_tensor (eta_screen G.phase) hθ) h₂
  have e₃ := F.tensor_sized hb ht (screen_tensor (zeta_screen G.phase) hθ) h₃
  have e₄ := F.tensor_sized hb ht (screen_tensor (kappa_screen G.phase) hθ) h₄
  exact ((((e₁.add e₂ he).add e₃ he).add e₄ he).add hd.abs he).mono (by linarith)

/-- The incoming derivative of the expansion is small in `L²` on every section. -/
theorem incoming_sized : Sized 2 (fun y => (fun p => NormalSlab.diff
    (Curvature.Time.Domain.closedInterval G.pos) (fun q => tau G.phase q θ) p (G.phase.B p θ))
      (F.Φ (t,y))) (K*η) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hs := screen_tensor (expansionB_screen (P := G.phase)) hθ
  obtain ⟨_,_,_,_,h₁,_⟩ := sum_terms hb.ordinary
  have h₂ : ContinuousOn ((fun p => NormalSlab.diff (Curvature.Time.Domain.closedInterval G.pos)
      (fun q => tau G.phase q θ) p (G.phase.B p θ)) ∘ F.Φ) (ClosedData.cylinder 0 S X) := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (![] : Word 0)).continuous.comp_continuousOn
      (F.comp_contDiffOn hs).continuousOn).congr fun z hz => ?_
    exact (expansion_along (P := G.phase) (p := F.Φ z) hz.1 hθ _ _).symm
  exact ⟨RaySup.slice h₂ ht,F.size_nonneg hb ht,(F.section_two h₂ ht).trans h₁⟩

end Sizes

end Face

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

include D in
theorem size_mul : 0 ≤ K*η ∧ (K*η)^2 ≤ K^2*η := by
  refine ⟨mul_nonneg D.K_pos.le D.size.1,?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith [D.size.1,D.size.2]) (sq_nonneg K)

theorem lapse_range (y : X) : D.phase.b ((D.sheet v θ t).Φ y) θ ∈ Icc K⁻¹ K :=
  (D.bounds v θ).nullLapse (t.val,y) (ClosedData.mem (p := (t.val,y)) t.property)

theorem lapse_le (y : X) : D.phase.b ((D.sheet v θ t).Φ y) θ ∈ Icc 0 K :=
  ⟨(inv_nonneg.mpr D.K_pos.le).trans (D.lapse_range v θ t y).1,(D.lapse_range v θ t y).2⟩

/-- `‖q‖₄ ≤ 10Kη` on every cut. -/
theorem optical_four : Sized 4 (fun y => D.opticalSize θ ((D.sheet v θ t).Φ y)) (10*(K*η)) :=
  (D.face v θ).optical_sized (D.bounds v θ) t.property

/-- The incoming derivative of the expansion is small in `L²` on every cut. -/
theorem incoming_two : Sized 2 (fun y => (fun p => NormalSlab.diff
    (Curvature.Time.Domain.closedInterval D.pos) (fun q => tau D.phase q θ) p (D.phase.B p θ))
      ((D.sheet v θ t).Φ y)) (K*η) :=
  (D.face v θ).incoming_sized (D.bounds v θ) t.property

/-- The bound of `Zτ` in `L²`. -/
def expansionZCost (K : ℝ) : ℝ := 2*K*(100*K^2+K)

/-- `Zτ` is small in `L²` on every cut. -/
theorem expansion_two : Sized 2 (fun y => expansionZ D.phase ((D.sheet v θ t).Φ y) θ ![])
    (expansionZCost K * η) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have hK := D.K_pos
  have hq := D.optical_four v θ t
  have hs := ((hq.mul hq).add (D.incoming_two v θ t).abs (by norm_num)).of_le
    (g := fun y => expansionZ D.phase ((D.sheet v θ t).Φ y) θ ![]) (c := 2*K) (by positivity)
    (((D.sheet v θ t).entry_smooth (screen_tensor (expansionZ_screen (P := D.phase)) hθ)
      ![]).continuous.congr fun y => congrArg (expansionZ D.phase ((D.sheet v θ t).Φ y) θ)
        (Subsingleton.elim _ _)) fun y => ?_
  · refine hs.mono ?_
    rw [expansionZCost]
    have h₁ := D.size_mul.2
    calc 2*K*(10*(K*η)*(10*(K*η)) + K*η) = 2*K*(100*(K*η)^2 + K*η) := by ring
      _ ≤ 2*K*(100*(K^2*η) + K*η) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      _ = _ := by ring
  · have h₁ := expansion_outgoing (P := D.phase) (p := (D.sheet v θ t).Φ y) t.property hθ D.vacuum
    rw [expansionZ_apply (P := D.phase) (p := (D.sheet v θ t).Φ y) t.property hθ,abs_mul]
    have hb := D.lapse_le v θ t y
    have h₀ := D.opticalSize_nonneg θ ((D.sheet v θ t).Φ y)
    obtain ⟨hc,hd⟩ := D.opticalSize_parts θ ((D.sheet v θ t).Φ y)
    have s₁ := D.phase.size_nonneg (p := (D.sheet v θ t).Φ y) (θ := θ)
      (two (D.phase.jet ((D.sheet v θ t).Φ y) θ).chi)
    have s₅ := abs_nonneg (D.phase.jet ((D.sheet v θ t).Φ y) θ).d
    set q := D.opticalSize θ ((D.sheet v θ t).Φ y)
    set c := D.phase.size ((D.sheet v θ t).Φ y) θ
      (two (D.phase.jet ((D.sheet v θ t).Φ y) θ).chi)
    set d := |(D.phase.jet ((D.sheet v θ t).Φ y) θ).d|
    set l := NormalSlab.diff (Curvature.Time.Domain.closedInterval D.pos)
      (fun q => tau D.phase q θ) ((D.sheet v θ t).Φ y) (D.phase.L ((D.sheet v θ t).Φ y) θ)
    set m := NormalSlab.diff (Curvature.Time.Domain.closedInterval D.pos)
      (fun q => tau D.phase q θ) ((D.sheet v θ t).Φ y) (D.phase.B ((D.sheet v θ t).Φ y) θ)
    have h₂ : |l| ≤ 3*q^2 := by
      refine h₁.trans ?_
      have r₁ : c^2 ≤ q^2 := pow_le_pow_left₀ s₁ hc 2
      have r₂ : d*c ≤ q^2 := by nlinarith
      have r₃ : √2 ≤ 2 := (Real.sqrt_le_left two_pos.le).mpr (by norm_num)
      nlinarith [mul_nonneg s₅ s₁,Real.sqrt_nonneg 2]
    have h₃ : |l - m| ≤ 3*q^2 + |m| := (abs_sub _ _).trans (add_le_add h₂ le_rfl)
    have h₄ : |D.phase.b ((D.sheet v θ t).Φ y) θ / 2| ≤ K/2 := by
      rw [abs_of_nonneg (by linarith [hb.1])]
      linarith [hb.2]
    rw [abs_of_nonneg (add_nonneg (mul_self_nonneg q) (abs_nonneg m))]
    refine (mul_le_mul h₄ h₃ (abs_nonneg _) (by positivity)).trans ?_
    nlinarith [mul_nonneg hK.le (sq_nonneg q),mul_nonneg hK.le (abs_nonneg m)]

/-- The differential of `b` along the chart is small in `L²`. -/
theorem lapse_slope : ContDiff ℝ ∞ (fun y => D.phase.b ((D.sheet v θ t).Φ y) θ) ∧
    eLpNorm (fderiv ℝ fun y => D.phase.b ((D.sheet v θ t).Φ y) θ) 2 volume ≤
      ENNReal.ofReal (4*(K*η)) := by
  have hf := joint_slab (joint_b (P := D.phase)) (mem_univ θ)
  refine ⟨(D.sheet v θ t).scalar_smooth hf,?_⟩
  obtain ⟨-,-,-,-,-,-,h₁⟩ := sum_terms (D.bounds v θ).ordinary
  have h₂ := (le_iSup₂ (f := fun (t : ℝ) (_ : t ∈ Icc 0 S) => (D.face v θ).leaf 2 (D.mag θ fun p =>
    AngularGeometry.one (D.phase.gradP θ (fun q => D.phase.b q θ) p)) t) t.val t.property).trans h₁
  have h₃ := ((D.face v θ).volume_leaf (D.bounds v θ).slices (D.bounds v θ).small one_le_two
    (by norm_num)
    (D.mag θ fun p => AngularGeometry.one (D.phase.gradP θ (fun q => D.phase.b q θ) p))
      t.property).trans (mul_le_mul' le_rfl h₂)
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 2) (g := fun y => D.mag θ (fun p =>
    AngularGeometry.one (D.phase.gradP θ (fun q => D.phase.b q θ) p)) ((D.face v θ).Φ (t.val,y)))
      (.of_forall fun y => ?_) 2).trans ((mul_le_mul' le_rfl h₃).trans_eq ?_)
  · refine ((D.sheet v θ t).scalar_slope y hf
      fun v' => ((D.plane v θ t).bounds_two y v').2).trans ?_
    exact mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
  · rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_mul zero_le_two]
    congr 1
    ring

/-- The section gradient of the expansion is small in `L²` for `dy`. -/
theorem gradient_two : Sized 2 (fun y => D.mag θ (D.expansionGradient θ) ((D.sheet v θ t).Φ y))
    (4 * (|expansionCost K prof| * η)) := by
  have hs := screen_tensor (gradP_screen (PhaseSlab.joint_tau D.phase)) (mem_univ θ)
  refine ⟨(D.sheet v θ t).mag_continuous hs,
    mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) D.size.1),?_⟩
  refine ((D.face v θ).volume_leaf (D.bounds v θ).slices (D.bounds v θ).small one_le_two
    (by norm_num) (D.mag θ (D.expansionGradient θ)) t.property).trans
      ((mul_le_mul' le_rfl (D.expansion_leaf v θ t)).trans ?_)
  rw [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_mul zero_le_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (expansionCost K prof)) D.size.1
  calc 2*(2*expansionCost K prof*η) = 4*(expansionCost K prof*η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by norm_num)

end Prepared

end Curvature.Optical.MassiveShear
