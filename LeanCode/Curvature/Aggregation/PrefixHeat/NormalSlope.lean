import Curvature.FIO.Face.Source
import Curvature.Optical.HessianProjection.Setting

/-!
# The slice derivative of the normal in coordinates

For Lemma `st:fd147-3:cut-heat`, step 2. In the normal labels `g_t(N,·) = -b d_xu`. The coordinate
derivative of this identity and the connection of the slice give
`g(∇_vN,w) = g(Γ(v,N),w) - ∂_vg(N,w) - ∂_vb d_xu(w) - b ∂²u(v,w)`, so that bounds of `g_t`, `b` and
`u` with the first derivatives of `g_t,b` and the first two of `u` bound the length of `∇N`.
-/

open Module Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.PrefixHeat

open Angular (Space Sphere)
open Chart (Form Lin christoffel)
open FIO.Face (christoffel_slice_le fderiv_le_slope lapse_smooth normal_derivative normal_norm_le
  slopeLength)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Buffer (BufferSlab ordinaryLength)
open Optical.Canonical (sliceBasis sliceBasis_ortho)
open Optical.NormalData (Event)
open Slab (side)

/-- The length of a form on slice vectors whose values on unit vectors are at most `K`. -/
theorem size_unit_le {J : Time.Domain} {D : NormalSlab J Space Space} {p : Event}
    (hp : p.1 ∈ J.carrier) {F : Form (ℝ × Space)} (h₁ : F (D.T p) = 0)
    (h₂ : ∀ Y, F Y (D.T p) = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v w : Space, D.slice p v v = 1 → D.slice p w w = 1 →
      |F ((0:ℝ),v) ((0:ℝ),w)| ≤ K) : PhaseSlab.size D p (two F) ≤ 3 * K := by
  have hc := sliceBasis_ortho (D := D) hp
  have hu (i : Fin 3) : D.slice p (sliceBasis D p i) (sliceBasis D p i) = 1 :=
    (hc i i).trans (if_pos rfl)
  obtain ⟨b,h₀,hs,hb⟩ := PhaseSlab.adapted_frame D hp hc
  refine (sq_le_sq₀ (PhaseSlab.size_nonneg D _) (by positivity)).mp ?_
  rw [PhaseSlab.size_sq D hp hb]
  refine (((finTwoArrowEquiv (Fin 4)).sum_comp fun x => ‖F (b x.1) (b x.2)‖ ^ 2).trans
    ?_).trans_le ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((Real.norm_eq_abs _).trans_le
        (h _ _ (hu i) (hu j))) 2).trans_eq
        (b := ∑ _i : Fin 3, ∑ _j : Fin 3, K ^ 2) ?_)
  · rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
    have e₁ : ∑ j, ‖F (b 0) (b j)‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
      rw [h₀,h₁]
      simp
    rw [e₁,zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ,h₀,h₂,norm_zero]
    simp only [hs,Real.norm_eq_abs]
    ring
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

section Point
variable {S Λ : ℝ} (B : BufferSlab S Λ) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space)

/-- The spatial differential `d_xu` of the phase in the normal labels. -/
def phaseSlope (t : ℝ) (y : Space) : Space →L[ℝ] ℝ := fderiv ℝ (fun y => B.phase.u (t,y,θ)) y

theorem phaseSlope_contDiff (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (phaseSlope B θ t) := by
  have h : ContDiff ℝ ∞ fun y => B.phase.u (t,y,θ) :=
    contMDiff_iff_contDiff.mp (PhaseSlab.slice_smooth B.phase (mem_univ θ) ht)
  exact h.fderiv_right (m := ∞) (by simp)

include ht

/-- `g_t(N,·) = -b d_xu`. -/
theorem lower_normal (y : Space) : B.slab.slice (t,y) (PhaseSlab.normal B.phase (t,y) θ) =
    -(B.phase.b (t,y) θ • phaseSlope B θ t y) := by
  ext w
  have h₁ : B.slab.slice (t,y) (B.phase.gradU (t,y) θ) w = phaseSlope B θ t y w :=
    (B.slab.grad_pair (p := (t,y)) ht (B.phase.phase θ) w).trans
      (congrArg (fun L : Space →L[ℝ] ℝ => L w) mfderiv_eq_fderiv)
  change B.slab.slice (t,y) (-(B.phase.b (t,y) θ • B.phase.gradU (t,y) θ)) w = _
  rw [map_neg,map_smul,neg_apply,smul_apply,h₁]
  rfl

/-- The slice derivative of the normal in the coordinates of the slice. -/
theorem normal_turn (v w : Space) : B.slab.slice (t,x) (PhaseSlab.covE B.slab (t,x)
      (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v)) w =
    B.slab.slice (t,x) (christoffel (fun y => B.slab.slice (t,y)) x v
        (PhaseSlab.normal B.phase (t,x) θ)) w -
      fderiv ℝ (fun y => B.slab.slice (t,y)) x v (PhaseSlab.normal B.phase (t,x) θ) w -
      (fderiv ℝ (fun y => B.phase.b (t,y) θ) x v * phaseSlope B θ t x w +
        B.phase.b (t,x) θ * fderiv ℝ (phaseSlope B θ t) x v w) := by
  have hm : ∀ y : Space, ((t,y) : Event) ∈ side (Icc 0 S) Space := fun y => ⟨ht,mem_univ y⟩
  have hi : ContDiff ℝ ∞ fun y : Space => ((t,y) : Event) := contDiff_const.prodMk contDiff_id
  have hG : DifferentiableAt ℝ (fun y => B.slab.slice (t,y)) x :=
    (B.slice_smooth.spatial ht).differentiable (by simp) x
  have hn₀ : ContDiffOn ℝ ∞ (fun q => PhaseSlab.normal B.phase q θ) (side (Icc 0 S) Space) :=
    (Buffer.vector_contDiff (Buffer.smooth_N B.phase θ)).snd
  have hn : DifferentiableAt ℝ (fun y => PhaseSlab.normal B.phase (t,y) θ) x :=
    (hn₀.comp_contDiff hi hm).differentiable (by simp) x
  have hb : DifferentiableAt ℝ (fun y => B.phase.b (t,y) θ) x :=
    ((Buffer.function_contDiff (lapse_smooth (B := B) (θ := θ))).comp_contDiff hi
      hm).differentiable (by simp) x
  have hd : DifferentiableAt ℝ (phaseSlope B θ t) x :=
    (phaseSlope_contDiff B θ ht).differentiable (by simp) x
  -- the coordinate derivative of the normal on the slice
  have e₁ : fderivWithin ℝ (fun q => PhaseSlab.normal B.phase q θ) (side (Icc 0 S) Space) (t,x)
      ((0:ℝ),v) = fderiv ℝ (fun y => PhaseSlab.normal B.phase (t,y) θ) x v := by
    have h₁ := (hn₀.differentiableOn (by simp) (t,x) (hm x)).hasFDerivWithinAt
    have h₂ : HasFDerivWithinAt (fun y : Space => ((t,y) : Event))
        ((0 : Space →L[ℝ] ℝ).prod (.id ℝ Space)) univ x :=
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    have h₃ := h₁.comp x h₂ fun y _ => hm y
    rw [hasFDerivWithinAt_univ] at h₃
    exact (congrArg (fun L : Space →L[ℝ] Space => L v) h₃.fderiv).symm
  have e₂ := normal_derivative (B := B) (θ := θ) (p := (t,x)) ht v
  rw [show fderivWithin ℝ (fun q => PhaseSlab.normal B.phase q θ)
    (side (Time.Domain.closedInterval B.pos).carrier Space) (t,x) ((0:ℝ),v) = _ from e₁] at e₂
  -- the derivative of `g(N,·) = -b du`
  have h₁ := hG.hasFDerivAt.clm_apply hn.hasFDerivAt
  have h₂ := (hb.hasFDerivAt.smul hd.hasFDerivAt).neg
  have h₄ := h₁.unique (h₂.congr_of_eventuallyEq (.of_forall fun y => lower_normal B θ ht y))
  have h₅ := congrArg (fun L : Space →L[ℝ] Space →L[ℝ] ℝ => L v w) h₄
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,neg_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul] at h₅
  rw [← sub_add_cancel (PhaseSlab.covE B.slab (t,x)
    (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v)) (christoffel (fun y => B.slab.slice (t,y))
      x v (PhaseSlab.normal B.phase (t,x) θ)),← e₂,map_add,add_apply]
  linarith

/-- The length of `∇N` from coordinate bounds of `g_t`, `b`, `u` and their derivatives. -/
theorem normal_slope_le {G₀ G₁ b₀ b₁ d₀ d₁ : ℝ} (hG₀ : ‖B.slab.slice (t,x)‖ ≤ G₀)
    (hG₁ : slopeLength (fun y => B.slab.slice (t,y)) x ≤ G₁) (hb₀ : |B.phase.b (t,x) θ| ≤ b₀)
    (hb₁ : ‖fderiv ℝ (fun y => B.phase.b (t,y) θ) x‖ ≤ b₁) (hd₀ : ‖phaseSlope B θ t x‖ ≤ d₀)
    (hd₁ : ‖fderiv ℝ (phaseSlope B θ t) x‖ ≤ d₁) :
    ordinaryLength B.phase θ .gradN (t,x) ≤
      3 * ((G₀ * (3/2 * Λ * G₁ * √Λ) + G₁ * √Λ + (b₁ * d₀ + b₀ * d₁)) * (√Λ * √Λ)) := by
  have hΛ := B.Λ_pos
  have p₀ : 0 ≤ G₀ := (norm_nonneg _).trans hG₀
  have p₁ : 0 ≤ G₁ := (Real.sqrt_nonneg _).trans hG₁
  have p₂ : 0 ≤ b₀ := (abs_nonneg _).trans hb₀
  have p₃ : 0 ≤ b₁ := (norm_nonneg _).trans hb₁
  have p₄ : 0 ≤ d₀ := (norm_nonneg _).trans hd₀
  have p₅ : 0 ≤ d₁ := (norm_nonneg (fderiv ℝ (phaseSlope B θ t) x)).trans hd₁
  set n := PhaseSlab.normal B.phase (t,x) θ with hn
  have hN : ‖n‖ ≤ √Λ := normal_norm_le (B := B) (θ := θ) (p := (t,x)) ht
  have hG : DifferentiableAt ℝ (fun y => B.slab.slice (t,y)) x :=
    (B.slice_smooth.spatial ht).differentiable (by simp) x
  have hg₁ : ‖fderiv ℝ (fun y => B.slab.slice (t,y)) x‖ ≤ G₁ := (fderiv_le_slope hG).trans hG₁
  have hΓ : ‖christoffel (fun y => B.slab.slice (t,y)) x‖ ≤ 3/2 * Λ * G₁ :=
    (christoffel_slice_le (B := B) (p := (t,x)) ht).trans
      (mul_le_mul_of_nonneg_left hG₁ (by positivity))
  refine size_unit_le (D := B.slab) (p := (t,x)) ht ?_ (fun Y => ?_) (by positivity)
    fun v w hv hw => ?_
  · refine ContinuousLinearMap.ext fun Y => ?_
    change PhaseSlab.observer B.slab (t,x) ((0:ℝ),PhaseSlab.covE B.slab (t,x)
      (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),(0:Space))) Y = 0
    rw [show (((0:ℝ),(0:Space)) : ℝ × Space) = 0 from rfl,map_zero,
      show (((0:ℝ),(0:Space)) : ℝ × Space) = 0 from rfl,map_zero,zero_apply]
  · change PhaseSlab.observer B.slab (t,x) ((0:ℝ),_) (B.slab.T (t,x)) = 0
    rw [PhaseSlab.observer_split B.slab (p := (t,x)) ht]
    change _ + B.slab.slice (t,x) _ (0:Space) = 0
    rw [map_zero]
    ring
  · have l (u : Space) (hu : B.slab.slice (t,x) u u = 1) : ‖u‖ ≤ √Λ := by
      have h := B.norm_le_length ht x u
      rwa [Buffer.length_eq_sqrt,hu,Real.sqrt_one,mul_one] at h
    have hv' := l v hv
    have hw' := l w hw
    change |PhaseSlab.observer B.slab (t,x) ((0:ℝ),PhaseSlab.covE B.slab (t,x)
      (fun q => PhaseSlab.normal B.phase q θ) ((0:ℝ),v)) ((0:ℝ),w)| ≤ _
    rw [PhaseSlab.observer_slice B.slab (p := (t,x)) ht,normal_turn B θ ht x v w,← hn]
    have s₁ : |B.slab.slice (t,x) (christoffel (fun y => B.slab.slice (t,y)) x v n) w| ≤
        G₀ * (3/2 * Λ * G₁ * √Λ) * (‖v‖ * ‖w‖) := by
      refine ((B.slab.slice (t,x)).le_opNorm₂ _ w).trans ?_
      have h := (christoffel (fun y => B.slab.slice (t,y)) x).le_opNorm₂ v n
      calc
        _ ≤ G₀ * (3/2 * Λ * G₁ * ‖v‖ * √Λ) * ‖w‖ := by gcongr; exact h.trans (by gcongr)
        _ = _ := by ring
    have s₂ : |fderiv ℝ (fun y => B.slab.slice (t,y)) x v n w| ≤ G₁ * √Λ * (‖v‖ * ‖w‖) := by
      refine ((fderiv ℝ (fun y => B.slab.slice (t,y)) x v).le_opNorm₂ n w).trans ?_
      have h := (fderiv ℝ (fun y => B.slab.slice (t,y)) x).le_opNorm v
      calc
        _ ≤ G₁ * ‖v‖ * √Λ * ‖w‖ := by gcongr; exact h.trans (by gcongr)
        _ = _ := by ring
    have s₃ : |fderiv ℝ (fun y => B.phase.b (t,y) θ) x v * phaseSlope B θ t x w| ≤
        b₁ * d₀ * (‖v‖ * ‖w‖) := by
      rw [abs_mul]
      have h := (fderiv ℝ (fun y => B.phase.b (t,y) θ) x).le_opNorm v
      have h' := (phaseSlope B θ t x).le_opNorm w
      calc
        _ ≤ b₁ * ‖v‖ * (d₀ * ‖w‖) :=
          mul_le_mul (h.trans (by gcongr)) (h'.trans (by gcongr)) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have s₄ : |B.phase.b (t,x) θ * fderiv ℝ (phaseSlope B θ t) x v w| ≤
        b₀ * d₁ * (‖v‖ * ‖w‖) := by
      rw [abs_mul]
      have h := (fderiv ℝ (phaseSlope B θ t) x).le_opNorm₂ v w
      calc
        _ ≤ b₀ * (d₁ * ‖v‖ * ‖w‖) :=
          mul_le_mul hb₀ (h.trans (by gcongr)) (abs_nonneg _) p₂
        _ = _ := by ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hv' hw' (norm_nonneg _)
      (Real.sqrt_nonneg _)) (by positivity))
    rw [add_mul,add_mul,add_mul]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add s₁ s₂)) ?_)
    exact (abs_add_le _ _).trans (add_le_add s₃ s₄)

end Point

end Curvature.Aggregation.PrefixHeat
